#!/bin/bash
# Build everything, then run the independent local checks side by side.
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
lean --version | grep -F 'Lean (version 4.37.0,'
out=$(mktemp -d); trap 'rm -rf "$out"' EXIT
lake build > "$out/build" 2>&1 || { cat "$out/build"; exit 1; }
tail -1 "$out/build" | sed 's/ ([0-9]* jobs)//'
test "$(grep -c 'declaration uses .sorry.' "$out/build" || true)" = 5 || {
  # A cached build replays warnings, so five are expected every time.
  echo 'Expected exactly five Challenge holes'; exit 1; }
lake env python3 scripts/audit.py > "$out/audit" 2>&1 & a=$!
# One module at a time: all nine together need more than 8 GB of memory.
( for x in Solution MatchedAnts.{Defs,Plane,Marks,Return,Escape,Words,Torus,Main}; do
    lake env leanchecker "$x" || { echo "leanchecker failed on $x"; exit 1; }
  done ) > "$out/kernel" 2>&1 & k=$!
lake env lean verification/Runs.lean > "$out/runs" 2>&1 & r=$!
python3 scripts/model.py > "$out/model" 2>&1 & m=$!
bad=0
wait $a || bad=1; cat "$out/audit"
wait $k && echo 'leanchecker replayed Solution and all eight proof modules.' || { cat "$out/kernel"; bad=1; }
wait $r || { cat "$out/runs"; bad=1; }
wait $m || { cat "$out/model"; bad=1; }
[ $bad = 0 ] || exit 1
diff <(tr -d ' ' < "$out/runs") <(head -7 "$out/model" | tr -d ' ')
diff verification/model.txt "$out/model"
echo 'Lean runs match the independent Python model.'
echo 'Local checks passed.'
