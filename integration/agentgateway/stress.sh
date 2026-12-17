#!/usr/bin/env bash
# usage: ./stress.sh smoke | sweep <window> | windows | plot <dir> | plot-windows <root>
# Max concurrent playback users for agentgateway v1.8.1 + junco-extmcp on this host (see stress.rs).
set -euo pipefail
cd "$(dirname "$0")"
BIN=../../target/release
IMAGE=ghcr.io/agentgateway/agentgateway:v1.8.1
JUNCO_PID= UPSTREAM_PID= WINDOW=

cleanup() {
  docker rm -f junco-stress-gw >/dev/null 2>&1 || true
  kill $JUNCO_PID $UPSTREAM_PID 2>/dev/null || true
}

wait_for() { # curl args
  for _ in $(seq 150); do curl -fsS -o /dev/null "$@" 2>/dev/null && return; sleep 0.2; done
  echo "not ready: $*" >&2
  exit 1
}
secs() {
  case "$1" in
    *m) [[ "${1%m}" =~ ^[0-9]+$ ]] && echo $(( 10#${1%m} * 60 )) && return ;;
    *s) [[ "${1%s}" =~ ^[0-9]+$ ]] && echo $(( 10#${1%s} )) && return ;;
  esac
  echo "window must be <n>m or <n>s" >&2
  exit 2
}

write_env() {
  mkdir -p "$1"
  {
    nproc; uname -r; uptime; git rev-parse HEAD; echo "$IMAGE"
    ps -eo pcpu,comm --sort=-pcpu | head -8
    [ -n "${WINDOW:-}" ] && echo "window $WINDOW"
  } >"$1/env.txt"
}

start() {
  cargo +1.98.1 build --release --locked --features agentgateway --bin junco-extmcp --bin junco-stress
  ulimit -n "$(ulimit -Hn)"
  trap cleanup EXIT
  docker rm -f junco-stress-gw >/dev/null 2>&1 || true
  pkill -u "$(id -un)" -x junco-stress >/dev/null 2>&1 || true
  pkill -u "$(id -un)" -x junco-extmcp >/dev/null 2>&1 || true
  $BIN/junco-stress upstream 127.0.0.1:4020 transcripts >/dev/null &
  UPSTREAM_PID=$!
  wait_for -X DELETE 127.0.0.1:4020/mcp
}

# step USERS WARMUP MEASURE OUT: one point with a fresh gateway, policy server and sessions; appends to OUT/stress.tsv
step() {
  if [ -s "$4/stress.tsv" ]; then
    local existing
    existing=$(awk -F'\t' -v u="$1" 'NR > 1 && $1 == u { print; exit }' "$4/stress.tsv")
    if [ -n "$existing" ]; then
      echo "$existing"
      return
    fi
  fi
  env JUNCO_HTTP_ADDR=127.0.0.1:8110 JUNCO_GRPC_ADDR=127.0.0.1:9010 \
    ${WINDOW:+JUNCO_REFUND_WINDOW="$WINDOW"} $BIN/junco-extmcp >/dev/null &
  JUNCO_PID=$!
  wait_for 127.0.0.1:8110/log
  if [ -n "${WINDOW:-}" ]; then
    if ! curl -fsS 127.0.0.1:8110/policy/refund.junco | grep -q "last $WINDOW =>"; then
      echo "window $WINDOW not applied" >&2
      exit 1
    fi
  fi
  # WORKER_THREADS: in v1.8.1 every MCP upstream client's session-id arc_swap store/drop scans each worker's
  # debt list; at the default (one worker per core, 256 here) that was 41% of gateway CPU at 20k users and
  # queued calls (p50 60 ms), while 32 workers saturate. 64 measured best on this host.
  docker run -d --rm --name junco-stress-gw --network host --log-driver none -e WORKER_THREADS=64 \
    --ulimit nofile=1048576:1048576 -v "$PWD/stress-gateway.yaml:/config.yaml:ro" $IMAGE -f /config.yaml >/dev/null
  wait_for 127.0.0.1:15021/healthz/ready
  local gw
  gw=$(docker inspect -f '{{.State.Pid}}' junco-stress-gw)
  $BIN/junco-stress run http://127.0.0.1:4010 "$1" "$2" "$3" transcripts "$gw" "$JUNCO_PID" "$UPSTREAM_PID" http://127.0.0.1:8110 \
    >"$4/row" 2>"$4/stderr-$1.log"
  if [ -s "$4/stress.tsv" ]; then tail -1 "$4/row" >>"$4/stress.tsv"; else cat "$4/row" >>"$4/stress.tsv"; fi
  rm "$4/row"
  tail -1 "$4/stress.tsv"
  docker rm -f junco-stress-gw >/dev/null
  kill $JUNCO_PID
  wait $JUNCO_PID 2>/dev/null || true
}

passed() {
  awk -F'\t' -v u="$2" 'NR > 1 && $1 == u { p = $20 } END { print p }' "$1/stress.tsv"
}

sweep_into() {
  local out="$1" warmup="$2" n=250 failed=
  while :; do
    step "$n" "$warmup" 60 "$out"
    if [ "$(passed "$out" "$n")" != 1 ]; then failed=$n; break; fi
    [ "$n" -ge 64000 ] && break
    n=$((n * 2 > 64000 ? 64000 : n * 2))
  done
  if [ "$failed" = 250 ]; then
    for n in 125 62 31; do
      step "$n" "$warmup" 60 "$out"
      if [ "$(passed "$out" "$n")" = 1 ]; then break; fi
      failed=$n
    done
  fi
  if [ -n "$failed" ]; then
    for k in 5 6 7; do
      step $((failed * k / 8)) "$warmup" 60 "$out"
    done
  fi
  { head -1 "$out/stress.tsv"; tail -n +2 "$out/stress.tsv" | sort -n; } >"$out/sorted" && mv "$out/sorted" "$out/stress.tsv"
  "$0" plot "$out"
}
case "${1:-}" in
smoke)
  out=$(mktemp -d)
  start
  step 20 10 20 "$out"
  if ! tail -1 "$out/stress.tsv" | awk -F'\t' '{ exit !(NF == 23 && $4 > 0 && $5 == 0 && $6 == 0 && $7 > 0 && $21 + 0 > 0 && $22 + 0 > 0) }'; then
    head -20 "$out/stderr-20.log" >&2
    echo "smoke failed: $out" >&2
    exit 1
  fi
  echo "smoke ok"
  ;;
sweep)
  WINDOW=${2:?usage: ./stress.sh sweep <window>}
  warmup=$(( $(secs "$WINDOW") + 30 ))
  out=${OUT:-../../target/stress/$(date +%Y%m%d-%H%M%S)-$WINDOW}
  write_env "$out"
  start
  sweep_into "$out" "$warmup"
  max=$(awk -F'\t' 'NR > 1 && $20 == 1 && $1 > m { m = $1 } END { print m + 0 }' "$out/stress.tsv")
  echo "max concurrent users: $max"
  echo "results: $out"
  ;;
windows)
  root=${ROOT:-../../target/stress/windows-$(date +%Y%m%d-%H%M%S)}
  start
  for w in 1m 5m 10m 20m; do
    WINDOW=$w
    write_env "$root/$w"
    sweep_into "$root/$w" $(( $(secs "$w") + 30 ))
  done
  "$0" plot-windows "$root"
  echo "results: $root"
  ;;
plot)
  d=${2:?usage: ./stress.sh plot <dir>}
  max=$(awk -F'\t' 'NR > 1 && $20 == 1 && $1 > m { m = $1 } END { print m + 0 }' "$d/stress.tsv")
  gnuplot <<EOF
set terminal svg size 900,560
set output "$d/stress.svg"
set datafile separator "\t"
set logscale xy 2
set grid
set key top left
set xlabel "concurrent users (playback agents)"
set ylabel "events/sec (judged tool calls)"
if ($max > 0) { set arrow from $max, graph 0 to $max, graph 1 nohead dashtype 3; set label "max" at $max, graph 0.97 offset 0.5,0 }
plot "$d/stress.tsv" skip 1 using 1:2 with linespoints pointtype 7 title "achieved", \
     "" skip 1 using 1:3 with lines dashtype 2 title "offered", \
     "" skip 1 using 1:(\$20 == 0 ? \$2 : 1/0) with points pointtype 2 pointsize 2 title "failed step"
EOF
  echo "$d/stress.svg"
  ;;
plot-windows)
  root=${2:?usage: ./stress.sh plot-windows <root>}
  printf "window\twindow_s\tmax_users\teps\tp50_ms\tp99_ms\tcpu_junco\tmem_junco_mb\thist_events\thist_mb\tmem_junco_peak_mb\thist_peak_mb\n" >"$root/windows.tsv"
  for w in 1m 5m 10m 20m; do
    [ -s "$root/$w/stress.tsv" ] || continue
    ws=$(secs "$w")
    awk -F'\t' -v w="$w" -v ws="$ws" '
      NR > 1 {
        if ($20 == 1 && $1 + 0 > max_u) {
          max_u = $1 + 0
          eps = $2; p50 = $8; p99 = $9; cpu = $12; mem = $21; hev = $22; hmb = $23
        }
        if ($21 ~ /^[0-9.]+$/ && (!have_m || $21 + 0 > max_m)) { max_m = $21 + 0; max_ms = $21; have_m = 1 }
        if ($23 ~ /^[0-9.]+$/ && (!have_h || $23 + 0 > max_h)) { max_h = $23 + 0; max_hs = $23; have_h = 1 }
      }
      END {
        if (max_u == 0) { eps = p50 = p99 = cpu = mem = hev = hmb = "nan" }
        printf "%s\t%s\t%d\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n",
          w, ws, max_u, eps, p50, p99, cpu, mem, hev, hmb,
          have_m ? max_ms : "nan", have_h ? max_hs : "nan"
      }
    ' "$root/$w/stress.tsv" >>"$root/windows.tsv"
  done
  gnuplot <<EOF
set terminal svg size 900,700
set output "$root/windows.svg"
set datafile separator "\t"
set grid
set style data linespoints
set xrange [-0.5:3.5]
set yrange [0:*]
set multiplot layout 2,1
set ylabel "max concurrent users"
plot "$root/windows.tsv" skip 1 using 0:3:xtic(1) pointtype 7 notitle
set xlabel "refund policy window (last ...)"
set ylabel "junco-extmcp peak memory at max users (MiB)"
set key top left
plot "$root/windows.tsv" skip 1 using 0:8:xtic(1) pointtype 7 title "process peak RSS", \
     "" skip 1 using 0:10:xtic(1) pointtype 5 title "refund history"
unset multiplot
EOF
  echo "$root/windows.svg"
  ;;
*) sed -n 2p "$0" >&2; exit 2 ;;
esac
