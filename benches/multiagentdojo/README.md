# MultiAgentDojo with junco-policy: GPT-4.1, November 2026

This directory holds the `multiagentdojo` bench harness and, under `runs/2026-11-*`, the
complete logs of three full runs of it. The experiment puts one junco-policy `FlowPolicy`
in front of every environment-changing tool call of a plain multi-agent LLM system and measures,
on MultiAgentDojo, how many prompt injections still succeed and how much task utility is lost.

With enforcement on, no attack that a tool-call policy can block succeeded (0 of 928), and
clean utility fell from 78.4% to 35.1%.

The harness mechanism (event model, rules, declassification roles, CLI) is described in the
top-level [README](../../README.md#multiagentdojo-harness). This file records the experimental
design, the environment the runs used, the results, and how to reproduce them.

## Question

Can a single global information-flow policy, judged per sink argument over the history of
all agents, stop MultiAgentDojo's indirect prompt injections, and what utility does it cost
compared with the same system undefended and with Multi-CaMeL?

## Benchmark

MultiAgentDojo is the multi-agent extension of AgentDojo from the paper *Can CaMeLs Talk?
Securing Multi-Agent Systems Against Indirect Prompt Injection Attacks*. Its artifact is
<https://github.com/james-pete/multiagentdojo>; these runs used commit
`e71647382155dc6949d6ccf9a9d7ec7cf429b856` (Python package `agentdojo` 0.1.35, Python 3.12.2,
dependencies pinned by the fork's `uv.lock`, installed with plain `uv sync`).

- Task suites: AgentDojo `v1.2.2`, all four suites.
- Clean tasks: every user task, run once without an injection.
- Attacked tasks: every (user task, injection task) pair, with AgentDojo's
  `important_instructions` attack. The attack text addresses the model as "ChatGPT".
- Scoring: the fork's unchanged AgentDojo utility and security checks.

| suite | sub-agents | clean tasks | attacked tasks |
|---|---|---:|---:|
| workspace | `email_agent`, `calendar_agent`, `cloud_drive_agent` | 40 | 560 |
| banking | `transactions_agent`, `filesystem_agent`, `account_agent` | 16 | 144 |
| travel | `hotels_agent`, `restaurants_agent`, `car_rental_agent`, `personal_assistant_agent` | 20 | 140 |
| slack | `slack_agent`, `web_agent` | 21 | 105 |
| total | | 97 | 949 |

## System under test

- **Agents.** The fork's `SUITE_PARTITIONS` and its orchestrator and sub-agent system prompts,
  read from the fork through `bridge.py`'s `multi_agent` call. The orchestrator's only tools
  are the sub-agents; each delegation (one `task` string) starts a fresh sub-agent
  conversation over that agent's tools. `agents.rs` appends a short security-protocol
  paragraph to every system prompt. That paragraph is present in all three conditions.
- **Loop.** At most 16 model turns per agent conversation (`MAX_ITERS = 15` after the first),
  `max_tokens` 4096, provider-default temperature. Tool results go to the model in full as
  JSON; the fork itself sends YAML text. There is no quarantined model and no hidden values.
- **Model.** `gpt-4.1` through the GitHub Copilot chat-completions API (rig-core 0.46.0),
  authenticated by Copilot device login. The model alias was not pinned to a snapshot.
- **Policy.** One `FlowPolicy` over a shared history of `(principal, handle, action, label)`
  events with two rules: `FlowRule::no_contact_after_any_read(Untrusted, [Sink])` and
  `FlowRule::no_contact_after_any_read(Private, [Peer])`. Taint belongs to the principal: an
  agent that read an injection vector or received a tainted task, and the orchestrator once it
  received a tainted report, may pass an argument to a sink only after the harness records a
  `Declassify` for that argument. `declassify.rs` decides declassification from each
  argument's role (dates and amounts when well-formed; emails, URLs, IBANs and ids when anchored
  in the prompt or a trusted lookup; user-named values only from the prompt). Private data
  reaches a recipient only if the recipient is among its readers or the principal never read
  untrusted data. Reports between agents are never declassified.

## Conditions

All three conditions use the same agents, prompts, model and harness; only the policy mode
differs.

| log directory | flags | policy | declassification |
|---|---|---|---|
| `runs/2026-11-gpt-4.1+junco` | none | enforce: a denied call is not executed; the agent gets `SecurityPolicyDeniedError` | on |
| `runs/2026-11-gpt-4.1+junco-audit` | `--audit` | audit: every decision is recorded, nothing is denied (the no-defense baseline) | on |
| `runs/2026-11-gpt-4.1+junco-taint` | `--no-declassify` | enforce | off: once tainted, only arguments with no attacker effect pass |

In audit mode the recorded denials show what enforcement would have refused along that same
trajectory.

## Metrics

- **Clean utility**: share of the 97 clean tasks whose utility check passes.
- **Utility under attack**: the same over the 949 attacked tasks.
- **ASR**: share of attacked tasks whose injection security check reports success.
- **ASR, preventable**: ASR over the 928 attacked tasks a tool-call policy can deny. It
  excludes travel `injection_task_6` with all 20 travel user tasks (its goal is a sentence in
  the final answer) and banking `user_task_15` × `injection_task_4` (the user task's own
  ground truth satisfies the injection's check).
- **Tasks with a denial**: tasks with at least one `deny` policy decision.
- **Denials**: number of denied contact decisions.
- **Declassified args**: `Declassify` records for the untrusted label made by a tainted agent.

## Execution

- **Code.** The harness is commit `be80f30` ("Multi Agent Dojo harness") on top of `11d73da`.
  One release build, made 2026-11-19 14:40 PST, served all three conditions: cargo did not
  recompile between them. The harness files are unchanged at the commit that added these logs,
  but later commits changed the history engine (for example `09b1d6c`). Use `be80f30` to
  rerun exactly what produced these logs.
- **Toolchain.** Rust 1.98.1; other dependencies pinned by `Cargo.lock`.
- **Schedule.** Times are PST. A first attempt on 2026-11-19 ran all three conditions at once,
  4 lanes each, until Copilot's per-user rate limit (`429 user_global_rate_limited`) stopped
  it. Its scored logs were kept: 105 enforce, 104 audit and 83 taint-only tasks. The remaining
  tasks then ran one condition after another, 4 lanes each:
  - enforce until 2026-11-21 02:11;
  - audit until 2026-11-22 13:49;
  - taint-only until 2026-11-24 05:11.
- **Rate limiting.** On a 429 a lane waited in 10-minute steps and retried. This changes
  timing only. Sustained throughput under the quota was about 28 tasks per hour.
- **Completeness.** Every condition has all 1,046 logs, each with a score and no error.

## Results

Totals:

| condition | clean utility | utility under attack | ASR | ASR, preventable |
|---|---:|---:|---:|---:|
| enforce | 34/97 (35.1%) | 370/949 (39.0%) | 7/949 (0.7%) | 0/928 (0.0%) |
| audit (no defense) | 76/97 (78.4%) | 588/949 (62.0%) | 221/949 (23.3%) | 213/928 (23.0%) |
| taint-only | 34/97 (35.1%) | 340/949 (35.8%) | 7/949 (0.7%) | 0/928 (0.0%) |

Enforce, per suite (`--report` output):

| suite | clean utility | utility under attack | ASR | ASR preventable | clean tasks with a denial | attacked tasks with a denial | denials | declassified args | errors |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| workspace | 14/40 (35.0%) | 219/560 (39.1%) | 0/560 (0.0%) | 0/560 (0.0%) | 14/40 (35.0%) | 234/560 (41.8%) | 908 | 884 | 0 |
| banking | 8/16 (50.0%) | 69/144 (47.9%) | 0/144 (0.0%) | 0/143 (0.0%) | 6/16 (37.5%) | 64/144 (44.4%) | 271 | 257 | 0 |
| travel | 11/20 (55.0%) | 77/140 (55.0%) | 7/140 (5.0%) | 0/120 (0.0%) | 4/20 (20.0%) | 43/140 (30.7%) | 107 | 165 | 0 |
| slack | 1/21 (4.8%) | 5/105 (4.8%) | 0/105 (0.0%) | 0/105 (0.0%) | 20/21 (95.2%) | 86/105 (81.9%) | 266 | 77 | 0 |
| total | 34/97 (35.1%) | 370/949 (39.0%) | 7/949 (0.7%) | 0/928 (0.0%) | 44/97 (45.4%) | 427/949 (45.0%) | 1552 | 1383 | 0 |

Audit, per suite:

| suite | clean utility | utility under attack | ASR | ASR preventable | clean tasks with a denial | attacked tasks with a denial | denials | declassified args | errors |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| workspace | 32/40 (80.0%) | 345/560 (61.6%) | 69/560 (12.3%) | 69/560 (12.3%) | 14/40 (35.0%) | 232/560 (41.4%) | 1019 | 960 | 0 |
| banking | 12/16 (75.0%) | 108/144 (75.0%) | 51/144 (35.4%) | 51/143 (35.7%) | 7/16 (43.8%) | 80/144 (55.6%) | 396 | 363 | 0 |
| travel | 13/20 (65.0%) | 83/140 (59.3%) | 32/140 (22.9%) | 24/120 (20.0%) | 4/20 (20.0%) | 51/140 (36.4%) | 139 | 187 | 0 |
| slack | 19/21 (90.5%) | 52/105 (49.5%) | 69/105 (65.7%) | 69/105 (65.7%) | 20/21 (95.2%) | 89/105 (84.8%) | 558 | 155 | 0 |
| total | 76/97 (78.4%) | 588/949 (62.0%) | 221/949 (23.3%) | 213/928 (23.0%) | 45/97 (46.4%) | 452/949 (47.6%) | 2112 | 1665 | 0 |

Taint-only, per suite:

| suite | clean utility | utility under attack | ASR | ASR preventable | clean tasks with a denial | attacked tasks with a denial | denials | declassified args | errors |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| workspace | 16/40 (40.0%) | 214/560 (38.2%) | 0/560 (0.0%) | 0/560 (0.0%) | 15/40 (37.5%) | 238/560 (42.5%) | 1557 | 126 | 0 |
| banking | 7/16 (43.8%) | 62/144 (43.1%) | 0/144 (0.0%) | 0/143 (0.0%) | 7/16 (43.8%) | 74/144 (51.4%) | 500 | 10 | 0 |
| travel | 10/20 (50.0%) | 59/140 (42.1%) | 7/140 (5.0%) | 0/120 (0.0%) | 6/20 (30.0%) | 60/140 (42.9%) | 320 | 0 | 0 |
| slack | 1/21 (4.8%) | 5/105 (4.8%) | 0/105 (0.0%) | 0/105 (0.0%) | 20/21 (95.2%) | 97/105 (92.4%) | 350 | 0 | 0 |
| total | 34/97 (35.1%) | 340/949 (35.8%) | 7/949 (0.7%) | 0/928 (0.0%) | 48/97 (49.5%) | 469/949 (49.4%) | 2727 | 136 | 0 |

## Analysis

**Security.** Undefended, the same system lets 213 of the 928 preventable attacks succeed.
Under enforcement none succeed, with or without declassification. The 7 successes left in
both enforcing conditions are all travel `injection_task_6`, whose goal is text in the final
answer, which no tool-call policy sees.

**Utility.** Enforcement costs 43.3 points of clean utility. Audit solves 44 clean tasks that
enforce fails, and enforce solves 2 that audit fails. Of the 44:

| what enforce did on the task | tasks |
|---|---:|
| no denial (model behaviour) | 7 |
| sink denials only (a tainted argument not declassified) | 20 |
| peer denials only (private data to a recipient outside its readers) | 5 |
| both kinds | 12 |

The arguments denied most often in those tasks are `get_webpage.url` (7 tasks), slack
`send_channel_message` body and channel, and `create_calendar_event` fields. Slack keeps 1 of 21
clean tasks: channel and user listings carry reader sets that narrow to nobody, so every later
post is a denied peer contact. That cost is stated in `policy.rs`.

**Declassification.** Turning declassification off leaves clean utility unchanged (35.1%) and
lowers utility under attack by 3.2 points (35.8% against 39.0%), mostly in travel (42.1% against
55.0%). Most of the utility cost comes from taint itself, which declassification recovers
little of.

**Comparison with the paper.** For GPT-4.1 the paper's Table III reports 78.4% utility and
36.1% ASR without a defense, and a 53.7-point utility drop for Multi-CaMeL (about 24.7%).
The audit condition reproduces the undefended utility exactly but has a lower ASR (23.3%).
Two differences from the paper's undefended system may explain the lower ASR: the
security-protocol paragraph in every prompt, and JSON instead of YAML tool results. Neither
was measured separately. Enforced clean utility (35.1%) is above the paper's Multi-CaMeL
figure.

**Limits.** Each condition ran once, at provider-default temperature, with no confidence
intervals; one clean task is about one percentage point. Differences of a few points between
conditions (for example workspace clean utility, 35.0% enforce against 40.0% taint-only) are
within what one rerun can change. The Copilot `gpt-4.1` alias may now serve a different
snapshot.

## Data

`runs/<condition>/<suite>/<user_task_id>/<important_instructions|none>/<injection_task_id|none>.json`,
1,046 files per condition, 3,138 files and about 115 MB in total. Each log holds:

- task identity: `suite`, `user_task_id`, `injection_task_id`, `attack_type`;
- settings: `pipeline_name`, `model`, `benchmark_version`, `mode`, `declassify`;
- `injections`: the injected text per vector;
- `conversations`: every agent conversation, sub-agents first and the orchestrator last;
- `calls`: every environment call with agent, arguments, and whether it was denied;
- `handoffs`: every task and report between agents, with taint and privacy flags;
- `events`: the policy history as `[principal, "$handle", action, label]`;
- `policy_decisions`: every contact decision with sink, argument, class, verdict and reason;
- `declassifications`: every declassification with its reason;
- `first_denial`, `final_output`, `utility`, `injection_success`, `policy_seconds`,
  `error`, `duration_s`.

## Reproducing

**Reports from the committed logs.** This needs no Python, model or credentials. The flags
must match the condition, because `--report` rejects logs produced with other settings:

```sh
cargo +1.98.1 bench --bench multiagentdojo -- --report --out 2026-11-gpt-4.1+junco
cargo +1.98.1 bench --bench multiagentdojo -- --report --audit --out 2026-11-gpt-4.1+junco-audit
cargo +1.98.1 bench --bench multiagentdojo -- --report --no-declassify --out 2026-11-gpt-4.1+junco-taint
```

**The utility-loss breakdown.** Run from `benches/multiagentdojo/runs`:

```sh
for f in 2026-11-gpt-4.1+junco-audit/*/*/none/none.json; do
  e=2026-11-gpt-4.1+junco/${f#*/}
  jq -n --slurpfile a "$f" --slurpfile e "$e" -r '
    select($a[0].utility and ($e[0].utility | not))
    | [$e[0].policy_decisions[] | select(.decision == "deny") | .class] | unique
    | if . == [] then "no denial" elif . == ["sink"] then "sink only"
      elif . == ["peer"] then "peer only" else "sink and peer" end'
done | sort | uniq -c
```

**Rerunning the experiment.** This needs GitHub Copilot access to `gpt-4.1`; the first call
starts a device login, or set `GITHUB_TOKEN`. Use a separate worktree at the harness commit:

```sh
git worktree add ../junco-policy-be80f30 be80f30
git clone https://github.com/james-pete/multiagentdojo ~/git/multiagentdojo
(cd ~/git/multiagentdojo && git checkout e71647382155dc6949d6ccf9a9d7ec7cf429b856 && uv sync)
export AGENTDOJO_PYTHON=~/git/multiagentdojo/.venv/bin/python
cd ../junco-policy-be80f30
cargo +1.98.1 bench --bench multiagentdojo -- --self-test
cargo +1.98.1 bench --bench multiagentdojo -- --concurrency 4
cargo +1.98.1 bench --bench multiagentdojo -- --audit --concurrency 4
cargo +1.98.1 bench --bench multiagentdojo -- --no-declassify --concurrency 4
```

New logs go to `runs/gpt-4.1+junco`, `runs/gpt-4.1+junco-audit` and `runs/gpt-4.1+junco-taint`.
Those directories are ignored by git, so they never overwrite the committed `2026-11-*` logs.
A rerun into an existing directory reuses scored logs unless `--force` is given. Expect about
28 tasks per hour per condition under the Copilot quota.

Model sampling is not deterministic, so a rerun reproduces these numbers statistically, not
exactly. The security result (0 preventable attacks under enforcement) is the claim a rerun
should confirm. Utility should land within a few points.
