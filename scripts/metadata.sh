#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
pin=376657d4d8127a301358b3f10bbcf535307ef954
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
curl -fsSL "https://codeload.github.com/PalomarRegistry/PalomarSubmission/tar.gz/$pin" -o "$work/source.tar.gz"
tar -xzf "$work/source.tar.gz" -C "$work"
PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$work/PalomarSubmission-$pin${PYTHONPATH:+:$PYTHONPATH}" python3 - "$pin" <<'PY'
import sys, yaml, json
from pathlib import Path
from scripts.submission_contract import load_formalization_metadata
p = Path('formalization.yaml')
load_formalization_metadata(p)
m = yaml.safe_load(p.read_text())
c = json.loads(Path('comparator.json').read_text())
w = yaml.load(Path('.github/workflows/palomar-preflight.yml').read_text(),Loader=yaml.BaseLoader)
j = w['jobs']['palomar-preflight']
assert list(w['on']) == ['workflow_dispatch']
assert j['uses'] == 'PalomarRegistry/PalomarSubmission/.github/workflows/submission.yml@'+sys.argv[1]
assert j['with']['pipeline_commit'] == sys.argv[1]
assert json.loads(j['with']['options'])['comparator_config_path']=='comparator.json'
assert [s['lean'] for s in m['alignment']['statements']] == c['theorem_names']
assert all(s['module']==c['solution_module'] for s in m['alignment']['statements'])
assert set(c['permitted_axioms'])==set(m['status']['axioms'])
print('Palomar metadata minimum, alignment and manual workflow pins passed at',sys.argv[1])
PY
