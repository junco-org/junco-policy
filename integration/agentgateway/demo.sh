#!/usr/bin/env bash
# usage: ./demo.sh up | injection | race | refund1..refund5 | sql <agent> "<SQL>" | mode enforce|audit | reset | down
set -euo pipefail
cd "$(dirname "$0")"
K="kubectl --context kind-junco-demo -n demo"

case "${1:-}" in
up)
  cargo +1.98.1 build --release --locked --features agentgateway --bin junco-extmcp
  ctx=$(mktemp -d)
  cp ../../target/release/junco-extmcp "$ctx/"
  docker build -t junco-extmcp:dev -f- "$ctx" <<'EOF'
FROM ubuntu:24.04
RUN apt-get update && apt-get install -y --no-install-recommends mysql-client && rm -rf /var/lib/apt/lists/*
COPY junco-extmcp /usr/local/bin/junco-extmcp
ENTRYPOINT ["junco-extmcp"]
EOF
  rm -rf "$ctx"
  kind get clusters | grep -qx junco-demo || kind create cluster --name junco-demo --config kind.yaml
  kind load docker-image junco-extmcp:dev --name junco-demo
  kubectl --context kind-junco-demo create namespace demo --dry-run=client -o yaml | kubectl --context kind-junco-demo apply -f -
  $K create configmap seed --from-file=seed.sql --dry-run=client -o yaml | $K apply -f -
  token=${GH_COPILOT_TOKEN:-$(python3 -c 'import json,os; print(json.load(open(os.path.expanduser("~/.config/junco-policy/copilot/copilot.json")))["github_token"])')}
  $K create secret generic copilot --from-literal=GH_COPILOT_TOKEN="$token" --dry-run=client -o yaml | $K apply -f -
  $K apply -f k8s.yaml
  $K rollout restart deploy/junco-policy deploy/agentgateway  # rebuilt image, changed config
  for d in mysql dbhub junco-policy agentgateway; do $K rollout status "deploy/$d" --timeout=300s; done
  echo "live page:  http://localhost:4100"
  echo "gateway UI: http://localhost:4000/ui"
  echo "database:   http://localhost:4200"
  ;;
injection | race)
  uv run agents.py "$1"
  if [ "$1" = race ]; then
    $K exec deploy/mysql -- mysql -uroot -pdemo acme -e "SELECT (SELECT stock FROM inventory WHERE sku='GPU-5090') AS stock_left, COALESCE(SUM(qty),0) AS units_sold, 5 AS units_existed FROM orders" 2>/dev/null
  fi
  ;;
refund[1-5])
  curl -sS --fail-with-body -X POST localhost:4100/reset
  case "$1" in
  # Slow payment processor: the first refund stays in flight. The trigger locks `faults`, so overlapping refunds
  # queue behind each other; two must fit the gateway's 10s upstream timeout.
  refund2 | refund4) fault="slow_secs = 4" ;;
  refund5) fault="fail_next = 1" ;;           # the processor fails the next refund
  *) fault="" ;;
  esac
  [ -z "$fault" ] || $K exec deploy/mysql -- mysql -uroot -pdemo acme -e "UPDATE faults SET $fault" 2>/dev/null
  uv run agents.py "$1"
  $K exec deploy/mysql -- mysql -uroot -pdemo acme -e "SELECT (SELECT COUNT(*) FROM approvals) AS approvals, COUNT(*) AS refunds, COALESCE(SUM(amount),0) AS paid FROM claim_refunds" 2>/dev/null
  ;;
sql) uv run agents.py sql "$2" "$3" ;;
mode) curl -fsS -X POST "localhost:4100/mode/$2" ;;
reset) curl -sS --fail-with-body -X POST localhost:4100/reset ;;
down) kind delete cluster --name junco-demo ;;
*) sed -n 2p "$0" >&2; exit 2 ;;
esac
