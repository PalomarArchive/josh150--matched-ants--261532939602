#!/bin/bash
# Check an export of the five theorems with a kernel written separately from Lean's own.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$(mktemp); trap 'rm -f "$out"' EXIT
names=$(python3 -c "import json; print(*json.load(open('comparator.json'))['theorem_names'])")
lake env leanexport Solution -- $names > "$out"
lake env lean4lean --import "$out"
echo "Lean4Lean accepted the export of the five compared theorems."
