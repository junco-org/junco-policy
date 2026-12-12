#!/usr/bin/env bash
# usage: ./stress.sh smoke | sweep | plot <dir>
# Max concurrent playback users for agentgateway v1.8.1 + junco-extmcp on this host (see stress.rs).
set -euo pipefail
cd "$(dirname "$0")"
BIN=../../target/release
IMAGE=ghcr.io/agentgateway/agentgateway:v1.8.1
JUNCO_PID= UPSTREAM_PID=

cleanup() {
  docker rm -f junco-stress-gw >/dev/null 2>&1 || true
  kill $JUNCO_PID $UPSTREAM_PID 2>/dev/null || true
}

wait_for() { # curl args
  for _ in $(seq 150); do curl -fsS -o /dev/null "$@" 2>/dev/null && return; sleep 0.2; done
  echo "not ready: $*" >&2
  exit 1
}

start() {
  cargo +1.98.1 build --release --locked --features agentgateway --bin junco-extmcp --bin junco-stress
  ulimit -n "$(ulimit -Hn)"
  trap cleanup EXIT
  $BIN/junco-stress upstream 127.0.0.1:4020 transcripts >/dev/null &
  UPSTREAM_PID=$!
  wait_for -X DELETE 127.0.0.1:4020/mcp
}

# step USERS WARMUP MEASURE OUT: one point with a fresh gateway, policy server and sessions; appends to OUT/stress.tsv
step() {
  JUNCO_HTTP_ADDR=127.0.0.1:8110 JUNCO_GRPC_ADDR=127.0.0.1:9010 $BIN/junco-extmcp >/dev/null &
  JUNCO_PID=$!
  wait_for 127.0.0.1:8110/log
  docker run -d --rm --name junco-stress-gw --network host --log-driver none \
    --ulimit nofile=1048576:1048576 -v "$PWD/stress-gateway.yaml:/config.yaml:ro" $IMAGE -f /config.yaml >/dev/null
  wait_for 127.0.0.1:15021/healthz/ready
  local gw
  gw=$(docker inspect -f '{{.State.Pid}}' junco-stress-gw)
  $BIN/junco-stress run http://127.0.0.1:4010 "$1" "$2" "$3" transcripts "$gw" "$JUNCO_PID" "$UPSTREAM_PID" \
    >"$4/row" 2>"$4/stderr-$1.log"
  if [ -s "$4/stress.tsv" ]; then tail -1 "$4/row" >>"$4/stress.tsv"; else cat "$4/row" >>"$4/stress.tsv"; fi
  rm "$4/row"
  tail -1 "$4/stress.tsv"
  docker rm -f junco-stress-gw >/dev/null
  kill $JUNCO_PID
  wait $JUNCO_PID 2>/dev/null || true
}

passed() { tail -1 "$1/stress.tsv" | cut -f20; }

case "${1:-}" in
smoke)
  out=$(mktemp -d)
  start
  step 20 10 20 "$out"
  if ! tail -1 "$out/stress.tsv" | awk -F'\t' '{ exit !($4 > 0 && $5 == 0 && $6 == 0 && $7 > 0) }'; then
    head -20 "$out/stderr-20.log" >&2
    echo "smoke failed: $out" >&2
    exit 1
  fi
  echo "smoke ok"
  ;;
sweep)
  out=../../target/stress/$(date +%Y%m%d-%H%M%S)
  mkdir -p "$out"
  { nproc; uname -r; uptime; git rev-parse HEAD; echo "$IMAGE"; ps -eo pcpu,comm --sort=-pcpu | head -8; } >"$out/env.txt"
  start
  n=250 failed=
  while :; do
    step $n 15 60 "$out"
    if [ "$(passed "$out")" != 1 ]; then failed=$n; break; fi
    [ $n -ge 64000 ] && break
    n=$((n * 2 > 64000 ? 64000 : n * 2))
  done
  if [ -n "$failed" ]; then
    for k in 5 6 7; do step $((failed * k / 8)) 15 60 "$out"; done
  fi
  { head -1 "$out/stress.tsv"; tail -n +2 "$out/stress.tsv" | sort -n; } >"$out/sorted" && mv "$out/sorted" "$out/stress.tsv"
  "$0" plot "$out"
  max=$(awk -F'\t' 'NR > 1 && $20 == 1 && $1 > m { m = $1 } END { print m + 0 }' "$out/stress.tsv")
  if [ -z "$failed" ]; then echo "max concurrent users: >= 64000 (harness cap)"; else echo "max concurrent users: $max"; fi
  echo "results: $out"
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
*) sed -n 2p "$0" >&2; exit 2 ;;
esac
