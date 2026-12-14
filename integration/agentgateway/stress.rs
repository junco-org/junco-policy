//! Stress harness for junco × agentgateway: playback agents and a playback MCP upstream.
//!
//! usage: junco-stress upstream ADDR DIR
//!        junco-stress run GATEWAY USERS WARMUP MEASURE DIR GATEWAY_PID JUNCO_PID UPSTREAM_PID JUNCO_HTTP
//!
//! DIR holds `refund1.json … refund5.json`, recorded by `RECORD=DIR ./demo.sh refundN`. An event is
//! one `tools/call` judged by junco and answered through the gateway; a user replays the five
//! scenarios back to back with fresh claim and approval ids.

use std::collections::HashMap;
use std::net::{IpAddr, Ipv4Addr};
use std::path::Path;
use std::sync::{Arc, Mutex, OnceLock};
use std::time::{Duration, Instant};

use axum::body::Bytes;
use axum::extract::State;
use axum::http::{HeaderMap, StatusCode};
use axum::response::{IntoResponse, Response};
use axum::routing::post;
use serde_json::{Value, json};
use tokio::task::JoinSet;
use tokio::time::sleep_until;

const DENY_MARK: &str = "Blocked by junco";
const IDS: [&str; 3] = ["c1", "a1", "a2"];
const MIN_ACHIEVED: f64 = 0.95;
const MAX_ERROR_RATE: f64 = 0.001;
const TIMEOUT: Duration = Duration::from_secs(30);
/// Users per loopback source address: ~2.2 connections per user, plus the previous step's
/// TIME_WAIT sockets on the same address, stay well under the 28k ephemeral port range.
const USERS_PER_ADDR: usize = 2048;
const SCENARIOS: usize = 5;

struct Call {
    session: u64,
    agent: String,
    sql: String,
    start: f64,
    end: f64,
    deny: bool,
    result: Value,
}

struct Scenario {
    name: String,
    calls: Vec<Call>,
    duration: f64,
}

fn load(dir: &Path) -> Vec<Scenario> {
    (1..=SCENARIOS)
        .map(|i| {
            let name = format!("refund{i}");
            let path = dir.join(format!("{name}.json"));
            let bad = |why: String| -> ! { panic!("{}: {why}", path.display()) };
            let doc: Value = std::fs::read(&path)
                .map_err(|e| e.to_string())
                .and_then(|b| serde_json::from_slice(&b).map_err(|e| e.to_string()))
                .unwrap_or_else(|e| bad(e));
            let calls: Vec<Call> = doc["calls"]
                .as_array()
                .unwrap_or_else(|| bad("no `calls` array".into()))
                .iter()
                .enumerate()
                .map(|(k, c)| {
                    let field = |f: &str| -> ! { bad(format!("call {k}: missing `{f}`")) };
                    Call {
                        session: c["session"].as_u64().unwrap_or_else(|| field("session")),
                        agent: c["agent"]
                            .as_str()
                            .unwrap_or_else(|| field("agent"))
                            .to_owned(),
                        sql: c["sql"].as_str().unwrap_or_else(|| field("sql")).to_owned(),
                        start: c["start"].as_f64().unwrap_or_else(|| field("start")),
                        end: c["end"].as_f64().unwrap_or_else(|| field("end")),
                        deny: c["verdict"].as_str().unwrap_or_else(|| field("verdict")) == "deny",
                        result: c["result"].clone(),
                    }
                })
                .collect();
            if calls.is_empty() {
                bad("no calls".into());
            }
            if calls.windows(2).any(|w| w[1].start < w[0].start) {
                bad("calls not sorted by start".into());
            }
            for (k, c) in calls.iter().enumerate() {
                if !IDS.iter().any(|id| {
                    c.sql.contains(&format!("'{id}'")) || c.sql.contains(&format!("\"{id}\""))
                }) {
                    bad(format!("call {k} names no quoted id of {IDS:?}: {}", c.sql));
                }
                if c.deny != c.result.is_null() {
                    bad(format!(
                        "call {k}: a deny has no result and an allow has one"
                    ));
                }
            }
            let duration = calls.iter().map(|c| c.end).fold(0.0, f64::max);
            Scenario {
                name,
                calls,
                duration,
            }
        })
        .collect()
}

/// Gives the recorded ids this loop's own suffix, so loops never share a claim or an approval.
fn instantiate(sql: &str, tag: &str) -> String {
    IDS.iter().fold(sql.to_owned(), |sql, id| {
        sql.replace(&format!("'{id}'"), &format!("'{id}{tag}'"))
            .replace(&format!("\"{id}\""), &format!("\"{id}{tag}\""))
    })
}

/// When call `j` is due, in playback seconds: after an earlier call that had finished when `j` was
/// recorded, it keeps its recorded think time after that call's playback completion; after one
/// still running, it keeps its recorded start offset.
fn due(spans: &[(f64, f64)], j: usize, sent: &[f64], done: &[f64]) -> f64 {
    let start = spans[j].0;
    (0..j)
        .map(|i| {
            let (s, e) = spans[i];
            if e <= start {
                done[i] + (start - e)
            } else {
                sent[i] + (start - s)
            }
        })
        .fold(if j == 0 { start } else { f64::NEG_INFINITY }, f64::max)
}

/// The JSON-RPC result of a gateway answer: SSE (last `data:` event) or plain JSON.
fn message(content_type: &str, body: &str) -> Result<Value, String> {
    let json = if content_type.starts_with("text/event-stream") {
        body.lines()
            .filter_map(|l| l.strip_prefix("data:"))
            .next_back()
            .ok_or("SSE answer without data")?
    } else {
        body
    };
    let mut msg: Value = serde_json::from_str(json.trim()).map_err(|e| format!("{e}: {body}"))?;
    if !msg["error"].is_null() {
        return Err(msg["error"].to_string());
    }
    Ok(msg["result"].take())
}

/// Whether junco denied the call.
fn verdict(content_type: &str, body: &str) -> Result<bool, String> {
    let result = message(content_type, body)?;
    Ok(result["isError"] == true
        && result["content"][0]["text"]
            .as_str()
            .is_some_and(|t| t.contains(DENY_MARK)))
}

// --- upstream ---

/// `scenario/index` → (recorded service time, recorded result)
type Recorded = HashMap<String, (Duration, Value)>;

async fn upstream(addr: &str, dir: &Path) {
    let recorded: Recorded = load(dir)
        .into_iter()
        .flat_map(|s| {
            s.calls.into_iter().enumerate().map(move |(i, c)| {
                (
                    format!("{}/{i}", s.name),
                    (Duration::from_secs_f64(c.end - c.start), c.result),
                )
            })
        })
        .collect();
    let app = axum::Router::new()
        .route(
            "/mcp",
            post(mcp)
                .get(|| async { StatusCode::METHOD_NOT_ALLOWED })
                .delete(|| async { StatusCode::OK }),
        )
        .with_state(Arc::new(recorded));
    let listener = tokio::net::TcpListener::bind(addr)
        .await
        .unwrap_or_else(|e| panic!("bind {addr}: {e}"));
    println!("junco-stress upstream: {addr}");
    axum::serve(listener, app).await.expect("upstream");
}

async fn mcp(State(recorded): State<Arc<Recorded>>, headers: HeaderMap, body: Bytes) -> Response {
    let Ok(msg) = serde_json::from_slice::<Value>(&body) else {
        return (StatusCode::BAD_REQUEST, "not JSON").into_response();
    };
    let Some(id) = msg.get("id").cloned() else {
        return StatusCode::ACCEPTED.into_response();
    };
    let result = match msg["method"].as_str() {
        Some("initialize") => json!({
            "protocolVersion": msg["params"]["protocolVersion"].as_str().unwrap_or("2025-06-18"),
            "capabilities": {"tools": {}},
            "serverInfo": {"name": "junco-playback", "version": "0.1.0"},
        }),
        Some("tools/list") => json!({"tools": [{
            "name": "execute_sql",
            "inputSchema": {"type": "object", "properties": {"sql": {"type": "string"}}, "required": ["sql"]},
        }]}),
        Some("tools/call") => {
            let Some((delay, result)) = headers
                .get("x-playback")
                .and_then(|v| v.to_str().ok())
                .and_then(|key| recorded.get(key))
            else {
                return (StatusCode::BAD_REQUEST, "missing or unknown x-playback").into_response();
            };
            if result.is_null() {
                // denied in the recording, let through now: the write succeeds at once
                json!({"content": [{"type": "text", "text": "{\"success\":true}"}], "isError": false})
            } else {
                tokio::time::sleep(*delay).await;
                result.clone()
            }
        }
        _ => json!({}),
    };
    axum::Json(json!({"jsonrpc": "2.0", "id": id, "result": result})).into_response()
}

// --- playback agents ---

struct Event {
    /// completion, seconds since the run started
    at: f64,
    /// latency minus the recorded upstream service time
    overhead: f64,
    scenario: usize,
    error: bool,
    mismatch: bool,
    denied: bool,
}

struct Ctx {
    url: String,
    scenarios: Vec<Scenario>,
    events: Mutex<Vec<Event>>,
    t0: Instant,
}

impl Ctx {
    fn push(&self, event: Event) {
        self.events.lock().unwrap().push(event);
    }
}

static TOOL: OnceLock<String> = OnceLock::new();

/// POSTs one JSON-RPC message; returns the session header and the raw answer.
async fn rpc(
    client: &reqwest::Client,
    url: &str,
    agent: &str,
    session: Option<&str>,
    playback: Option<&str>,
    body: &Value,
) -> Result<(Option<String>, String, String), String> {
    let mut req = client
        .post(url)
        .header("content-type", "application/json")
        .header("accept", "application/json, text/event-stream")
        .header("x-agent", agent)
        .body(body.to_string());
    if let Some(id) = session {
        req = req.header("mcp-session-id", id);
    }
    if let Some(key) = playback {
        req = req.header("x-playback", key);
    }
    let resp = req.send().await.map_err(chain)?;
    let status = resp.status();
    let header = |name: &str| {
        resp.headers()
            .get(name)
            .and_then(|v| v.to_str().ok())
            .map(str::to_owned)
    };
    let session = header("mcp-session-id");
    let content_type = header("content-type").unwrap_or_default();
    let text = resp.text().await.map_err(chain)?;
    if !status.is_success() {
        return Err(format!("{status}: {text}"));
    }
    Ok((session, content_type, text))
}

/// The error with its causes: reqwest's own message hides the OS error.
fn chain(e: reqwest::Error) -> String {
    let mut text = e.to_string();
    let mut cause = std::error::Error::source(&e);
    while let Some(c) = cause {
        text = format!("{text}: {c}");
        cause = c.source();
    }
    text
}

/// initialize, notifications/initialized, tools/list → session id
async fn open(client: &reqwest::Client, url: &str, agent: &str) -> Result<String, String> {
    let init = json!({"jsonrpc": "2.0", "id": 0, "method": "initialize", "params": {
        "protocolVersion": "2025-06-18",
        "capabilities": {},
        "clientInfo": {"name": "junco-stress", "version": "0.1.0"},
    }});
    let (session, ct, body) = rpc(client, url, agent, None, None, &init).await?;
    message(&ct, &body)?;
    let session = session.ok_or("initialize: no mcp-session-id")?;
    let initialized = json!({"jsonrpc": "2.0", "method": "notifications/initialized"});
    rpc(client, url, agent, Some(&session), None, &initialized).await?;
    let list = json!({"jsonrpc": "2.0", "id": 1, "method": "tools/list"});
    let (_, ct, body) = rpc(client, url, agent, Some(&session), None, &list).await?;
    if TOOL.get().is_none() {
        let tools = message(&ct, &body)?;
        let name = tools["tools"]
            .as_array()
            .into_iter()
            .flatten()
            .filter_map(|t| t["name"].as_str())
            .find(|n| n.ends_with("execute_sql"))
            .ok_or_else(|| format!("no execute_sql tool: {body}"))?;
        let _ = TOOL.set(name.to_owned());
    }
    Ok(session)
}

/// Replays one scenario; `Err` when a session could not be opened.
async fn playback(
    ctx: &Arc<Ctx>,
    client: &reqwest::Client,
    si: usize,
    tag: &str,
) -> Result<(), ()> {
    let sc = &ctx.scenarios[si];
    let spans: Vec<(f64, f64)> = sc.calls.iter().map(|c| (c.start, c.end)).collect();
    let n = spans.len();
    let t = Instant::now();
    let mut sent = vec![0.0; n];
    let mut done = vec![f64::NAN; n];
    let mut sessions: HashMap<u64, (String, String)> = HashMap::new();
    let mut set = JoinSet::new();
    let mut outcome = Ok(());
    for (j, call) in sc.calls.iter().enumerate() {
        while (0..j).any(|i| spans[i].1 <= call.start && done[i].is_nan()) {
            let (i, at) = set
                .join_next()
                .await
                .expect("a pending call")
                .expect("call task");
            done[i] = at;
        }
        if let std::collections::hash_map::Entry::Vacant(slot) = sessions.entry(call.session) {
            let begin = Instant::now();
            match open(client, &ctx.url, &call.agent).await {
                Ok(id) => {
                    slot.insert((id, call.agent.clone()));
                }
                Err(e) => {
                    eprintln!("session {}/{j}: {e}", sc.name);
                    ctx.push(Event {
                        at: ctx.t0.elapsed().as_secs_f64(),
                        overhead: begin.elapsed().as_secs_f64(),
                        scenario: si,
                        error: true,
                        mismatch: false,
                        denied: false,
                    });
                    outcome = Err(());
                    break;
                }
            }
        }
        sleep_until((t + Duration::from_secs_f64(due(&spans, j, &sent, &done))).into()).await;
        sent[j] = t.elapsed().as_secs_f64();
        let (ctx, client) = (ctx.clone(), client.clone());
        let session = sessions[&call.session].0.clone();
        let sql = instantiate(&call.sql, tag);
        let body = json!({"jsonrpc": "2.0", "id": j + 2, "method": "tools/call",
            "params": {"name": TOOL.get().expect("tool name"), "arguments": {"sql": sql}}});
        set.spawn(async move {
            let call = &ctx.scenarios[si].calls[j];
            let key = format!("{}/{j}", ctx.scenarios[si].name);
            let begin = Instant::now();
            let observed = rpc(
                &client,
                &ctx.url,
                &call.agent,
                Some(&session),
                Some(&key),
                &body,
            )
            .await
            .and_then(|(_, ct, body)| verdict(&ct, &body));
            let latency = begin.elapsed().as_secs_f64();
            if let Err(e) = &observed {
                eprintln!("call {key}: {e}");
            }
            let served = matches!(observed, Ok(false)) && !call.deny;
            ctx.push(Event {
                at: ctx.t0.elapsed().as_secs_f64(),
                overhead: latency - if served { call.end - call.start } else { 0.0 },
                scenario: si,
                error: observed.is_err(),
                mismatch: observed.as_ref().is_ok_and(|&d| d != call.deny),
                denied: observed.unwrap_or(false),
            });
            (j, t.elapsed().as_secs_f64())
        });
    }
    while set.join_next().await.is_some() {}
    // one at a time, bodies drained: concurrent or unread DELETEs each cost a connection
    let (client, url) = (client.clone(), ctx.url.clone());
    tokio::spawn(async move {
        for (id, agent) in sessions.into_values() {
            let req = client
                .delete(&url)
                .header("mcp-session-id", id)
                .header("x-agent", agent);
            if let Ok(resp) = req.send().await {
                let _ = resp.bytes().await;
            }
        }
    });
    outcome
}

async fn user(ctx: Arc<Ctx>, u: usize, users: usize, cycle: f64) {
    sleep_until((ctx.t0 + Duration::from_secs_f64(cycle * u as f64 / users as f64)).into()).await;
    let source = Ipv4Addr::new(127, 0, (1 + u / USERS_PER_ADDR) as u8, 1);
    let client = reqwest::Client::builder()
        .no_proxy()
        .http1_only()
        .tcp_nodelay(true)
        .timeout(TIMEOUT)
        .local_address(IpAddr::V4(source))
        .build()
        .expect("http client");
    let mut n = 0;
    loop {
        if playback(&ctx, &client, (u + n) % SCENARIOS, &format!("u{u}n{n}"))
            .await
            .is_err()
        {
            tokio::time::sleep(Duration::from_secs(1)).await;
        }
        n += 1;
    }
}

/// utime + stime of a process, in clock ticks
fn ticks(pid: u32) -> u64 {
    let stat = std::fs::read_to_string(format!("/proc/{pid}/stat")).unwrap_or_default();
    let fields: Vec<&str> = stat
        .rsplit_once(')')
        .map(|(_, rest)| rest.split_whitespace().collect())
        .unwrap_or_default();
    // fields 14 and 15 of proc(5), counted from the state field (3)
    [11, 12]
        .iter()
        .filter_map(|&k| fields.get(k)?.parse::<u64>().ok())
        .sum()
}

/// Peak resident set size of a process so far, in MiB (`VmHWM` of proc(5)); NaN if unreadable.
fn peak_rss_mb(pid: u32) -> f64 {
    std::fs::read_to_string(format!("/proc/{pid}/status"))
        .ok()
        .and_then(|status| {
            status.lines().find_map(|l| {
                l.strip_prefix("VmHWM:")?
                    .trim()
                    .strip_suffix("kB")?
                    .trim()
                    .parse::<f64>()
                    .ok()
            })
        })
        .map_or(f64::NAN, |kb| kb / 1024.0)
}

/// Peak refund-history events and MiB from `junco-extmcp`'s `/stats`; NaN on any failure.
async fn junco_stats(junco_http: &str) -> (f64, f64) {
    let url = format!("{}/stats", junco_http.trim_end_matches('/'));
    let Ok(client) = reqwest::Client::builder()
        .no_proxy()
        .timeout(TIMEOUT)
        .build()
    else {
        return (f64::NAN, f64::NAN);
    };
    let Ok(resp) = client.get(url).send().await else {
        return (f64::NAN, f64::NAN);
    };
    if !resp.status().is_success() {
        return (f64::NAN, f64::NAN);
    }
    let Ok(text) = resp.text().await else {
        return (f64::NAN, f64::NAN);
    };
    let Ok(doc) = serde_json::from_str::<Value>(&text) else {
        return (f64::NAN, f64::NAN);
    };
    match (
        doc["refund_events_peak"].as_f64(),
        doc["refund_bytes_peak"].as_f64(),
    ) {
        (Some(events), Some(bytes)) => (events, bytes / 1_048_576.0),
        _ => (f64::NAN, f64::NAN),
    }
}

fn percentile(sorted: &[f64], p: usize) -> f64 {
    sorted
        .get((sorted.len() * p / 100).min(sorted.len().saturating_sub(1)))
        .copied()
        .unwrap_or(f64::NAN)
}

async fn run(args: &[String]) {
    let [
        gateway,
        users,
        warmup,
        measure,
        dir,
        gw_pid,
        junco_pid,
        upstream_pid,
        junco_http,
    ] = args
    else {
        usage()
    };
    let num = |s: &String| s.parse::<f64>().unwrap_or_else(|_| usage());
    let users = users.parse::<usize>().unwrap_or_else(|_| usage());
    let (warmup, measure) = (num(warmup), num(measure));
    let pids: Vec<u32> = [gw_pid, junco_pid, upstream_pid]
        .into_iter()
        .map(|p| p.parse().unwrap_or_else(|_| usage()))
        .chain([std::process::id()])
        .collect();
    let scenarios = load(Path::new(dir));
    let cycle: f64 = scenarios.iter().map(|s| s.duration).sum();
    let per_cycle: usize = scenarios.iter().map(|s| s.calls.len()).sum();
    let offered = users as f64 * per_cycle as f64 / cycle;
    let ctx = Arc::new(Ctx {
        url: format!("{}/mcp", gateway.trim_end_matches('/')),
        scenarios,
        events: Mutex::new(Vec::new()),
        t0: Instant::now(),
    });
    for u in 0..users {
        tokio::spawn(user(ctx.clone(), u, users, cycle));
    }
    let (from, to) = (cycle + warmup, cycle + warmup + measure);
    sleep_until((ctx.t0 + Duration::from_secs_f64(from)).into()).await;
    let before: Vec<u64> = pids.iter().map(|&p| ticks(p)).collect();
    sleep_until((ctx.t0 + Duration::from_secs_f64(to)).into()).await;
    let after: Vec<u64> = pids.iter().map(|&p| ticks(p)).collect();
    let mem_junco_mb = peak_rss_mb(pids[1]);
    let (hist_events, hist_mb) = junco_stats(junco_http).await;

    let events = ctx.events.lock().unwrap();
    let window: Vec<&Event> = events
        .iter()
        .filter(|e| (from..to).contains(&e.at))
        .collect();
    let calls = window.len();
    let count = |f: &dyn Fn(&Event) -> bool| window.iter().filter(|e| f(e)).count();
    let errors = count(&|e| e.error);
    let mismatches = count(&|e| e.mismatch);
    let denies = count(&|e| e.denied);
    let mut overhead: Vec<f64> = window.iter().map(|e| e.overhead * 1000.0).collect();
    overhead.sort_by(f64::total_cmp);
    let third = measure / 3.0;
    let drift = count(&|e| e.at >= to - third) as f64 / count(&|e| e.at < from + third) as f64;
    let eps = calls as f64 / measure;
    let cores: Vec<String> = before
        .iter()
        .zip(&after)
        .map(|(b, a)| format!("{:.2}", (a - b) as f64 / 100.0 / measure))
        .collect();
    let per_scenario: Vec<String> = (0..SCENARIOS)
        .map(|s| format!("{:.1}", count(&|e| e.scenario == s) as f64 / measure))
        .collect();
    let pass = calls > 0
        && errors as f64 / calls as f64 <= MAX_ERROR_RATE
        && mismatches == 0
        && eps >= MIN_ACHIEVED * offered;
    println!(
        "users\teps\toffered\tcalls\terrors\tmismatches\tdenies\tp50_ms\tp99_ms\tdrift\tcpu_gateway\tcpu_junco\tcpu_upstream\tcpu_loadgen\teps_refund1\teps_refund2\teps_refund3\teps_refund4\teps_refund5\tpass\tmem_junco_mb\thist_events\thist_mb"
    );
    println!(
        "{users}\t{eps:.1}\t{offered:.1}\t{calls}\t{errors}\t{mismatches}\t{denies}\t{:.1}\t{:.1}\t{drift:.3}\t{}\t{}\t{}\t{mem_junco_mb:.1}\t{hist_events:.0}\t{hist_mb:.1}",
        percentile(&overhead, 50),
        percentile(&overhead, 99),
        cores.join("\t"),
        per_scenario.join("\t"),
        u8::from(pass),
    );
    std::process::exit(0);
}

fn usage() -> ! {
    eprintln!(
        "usage: junco-stress upstream ADDR DIR\n       junco-stress run GATEWAY USERS WARMUP MEASURE DIR GATEWAY_PID JUNCO_PID UPSTREAM_PID JUNCO_HTTP"
    );
    std::process::exit(2)
}

#[tokio::main]
async fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.as_slice() {
        [cmd, addr, dir] if cmd == "upstream" => upstream(addr, Path::new(dir)).await,
        [cmd, rest @ ..] if cmd == "run" => run(rest).await,
        _ => usage(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn due_keeps_think_times_and_overlap_offsets() {
        // 0: [0,1]; 1: [3,8] after 0 finished; 2: [4,5] while 1 runs; 3: [9,10] after all
        let spans = [(0.0, 1.0), (3.0, 8.0), (4.0, 5.0), (9.0, 10.0)];
        let sent = [0.0, 4.5, 5.5, 0.0];
        let done = [1.5, 12.0, 6.0, f64::NAN];
        assert_eq!(due(&spans, 0, &sent, &done), 0.0);
        assert_eq!(
            due(&spans, 1, &sent, &done),
            3.5,
            "think time after 0's completion"
        );
        assert_eq!(due(&spans, 2, &sent, &done), 5.5, "1s after 1 was sent");
        assert_eq!(due(&spans, 3, &sent, &done), 13.0, "1s after 1 completed");
    }

    #[test]
    fn verdict_reads_sse_json_and_errors() {
        let allow = "event: message\ndata: {\"jsonrpc\":\"2.0\",\"id\":2,\"result\":{\"content\":[{\"type\":\"text\",\"text\":\"ok\"}],\"isError\":false}}\n\n";
        assert_eq!(verdict("text/event-stream", allow), Ok(false));
        let deny = r#"{"jsonrpc":"2.0","id":2,"result":{"content":[{"type":"text","text":"x. Blocked by junco refund policy: y."}],"isError":true}}"#;
        assert_eq!(verdict("application/json", deny), Ok(true));
        let failed = r#"{"jsonrpc":"2.0","id":2,"result":{"content":[{"type":"text","text":"processor down"}],"isError":true}}"#;
        assert_eq!(verdict("application/json", failed), Ok(false));
        let error = r#"{"jsonrpc":"2.0","id":2,"error":{"code":-32603,"message":"boom"}}"#;
        assert!(verdict("application/json", error).is_err());
    }

    #[test]
    fn instantiate_tags_both_quote_styles() {
        assert_eq!(
            instantiate(r#"INSERT INTO x VALUES ('c1', "a1", 'a2', 'c10')"#, "u1n2"),
            r#"INSERT INTO x VALUES ('c1u1n2', "a1u1n2", 'a2u1n2', 'c10')"#
        );
    }

    #[test]
    fn peak_rss_reads_own_process() {
        assert!(peak_rss_mb(std::process::id()) > 0.0);
    }
}
