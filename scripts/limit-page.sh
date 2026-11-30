#!/usr/bin/env bash
set -euo pipefail

cd "$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd -P)"
usage() {
    echo 'usage: scripts/limit-page.sh mlimit|rlimit OUTDIR' >&2
    exit 2
}
(( $# == 2 )) || usage
matrix=$1
outdir=$2
case $matrix in
    mlimit|rlimit) ;;
    *) usage ;;
esac
mkdir -p "$outdir"

status=0
cargo test --locked --release --test "$matrix" -- --test-threads=1 2>&1 | tee "$outdir/$matrix.log" || {
    pipeline=("${PIPESTATUS[@]}")
    (( pipeline[1] == 0 )) || exit "${pipeline[1]}"
    status=${pipeline[0]}
}

python3 - "$matrix" "$outdir/$matrix.log" "$outdir/index.html" "${GITHUB_SHA:-$(git rev-parse HEAD)}" <<'PY'
import os
import re
import sys
from datetime import datetime, timezone
from html import escape
from pathlib import Path

matrix, log, page, sha = sys.argv[1:]
matrices = {
    "mlimit": (
        "Memory-limit (<code>mlimit</code>) test matrix", "Budget half",
        {
            "history": "History half (mlimit − mlimit/2, soft)",
            "interner": "Graph half (mlimit/2): interned values",
            "arena": "Graph half (mlimit/2): rule arenas",
            "shared": "Graph half (mlimit/2): rules and values",
        },
        {"ok": "completes, no error", "err": "fails with the expected error, state unchanged"},
    ),
    "rlimit": (
        "Resource-limit (<code>rlimit</code>) test matrix", "Budget phase",
        {
            "meter": "Metered alone: work and publication checkpoints share one budget",
            "compile": "Compilation: ValidatorBuilder::add_rule, TracePolicy::new, LockPolicy::new",
            "append": "Appends: History::push (fresh budget), try_clone and from_events (one shared budget)",
            "scan": "Scans: Validator::check / permits and TracePolicy::decide replaying the history",
        },
        {
            "ok": "completes, no error",
            "err": "fails with ResourceLimitExceeded { used: limit, limit }, state unchanged, the next call gets a fresh budget",
        },
    ),
}
heading, column, segments, expectations = matrices[matrix]
rows = []
for line in Path(log).read_text(encoding="utf-8").splitlines():
    if not re.match(r"^test .* \.\.\. ", line):
        continue
    match = re.fullmatch(r"test (([a-z]+)_(ok|err)_([a-z0-9_]+)) \.\.\. (ok|FAILED|ignored)", line)
    if not match or match[2] not in segments:
        sys.exit(f"limit-page: test name outside the matrix: {line}")
    name, segment, expectation, behaviour, result = match.groups()
    style = '' if result == 'ok' else ' style="color:#b00"'
    rows.append(f"<tr><td>{segments[segment]}</td><td>{expectations[expectation]}</td>"
                f"<td>{behaviour.replace('_', ' ')}<br><code>{name}</code></td><td{style}>{result}</td></tr>")

commit = f"<code>{escape(sha)}</code>"
if repo := os.environ.get("GITHUB_REPOSITORY"):
    commit = f'<a href="https://github.com/{escape(repo)}/commit/{escape(sha)}">{commit}</a>'
stamp = datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")
Path(page).write_text(f'''<!doctype html><html lang="en"><meta charset="utf-8">
<title>junco-policy {matrix} test matrix</title>
<style>table {{border-collapse: collapse}} th, td {{padding: .4em; border: 1px solid; text-align: left}}</style>
<h1>{heading}</h1>
<p>Commit {commit} · {stamp}. Source: tests/{matrix}.rs; the same binary runs in CI.</p>
<table>
<tr><th>{column}</th><th>Expectation</th><th>Behaviour (test)</th><th>Result</th></tr>
{chr(10).join(rows)}
</table>
<p><a href="../">Site index</a> · <a href="{matrix}.log">raw test log</a></p>
</html>
''', encoding="utf-8")
PY
exit "$status"
