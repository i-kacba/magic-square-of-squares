#!/bin/sh
# Assemble the rational-entry zoo and its analysis.  usage: final.sh NTRI NLINE
set -e
cd "$(dirname "$0")/.."
NTRI=${1:-67108864}; NLINE=${2:-8388608}
SAGE_PYTHON=${SAGE_PYTHON:-"sage -python"}
INPUTS="data/runs/tri6144.orbit0.txt:tri-o0-X6144"
for f in data/runs/tri8192.*.txt; do [ -f "$f" ] && INPUTS="$INPUTS $f:tri-all-X8192"; done
for f in data/runs/line8388608.*.txt; do [ -f "$f" ] && INPUTS="$INPUTS $f:line-N8388608"; done
python3 code/build_zoo.py data/zoo_exhaustive.tsv $NTRI $NLINE $INPUTS
# analyse (light) every exhaustive-run member; the catalogue was analysed separately (data/sixcat30.jsonl)
cd code
nice -n 19 $SAGE_PYTHON analyze.py ../data/zoo_exhaustive.tsv ../data/zoo_exhaustive.jsonl
# heavy (phase rank): degree <= 4 members and positive members with max entry <= 1e6
python3 - <<'EOF'
import json
sel = []
for l in open('../data/zoo_exhaustive.jsonl'):
    r = json.loads(l)
    mx = max(abs(c) for c in r['cells'])
    if r['degree'] <= 4 or (r['positive'] and mx <= 10**6):
        sel.append(f"{r['m']} {r['S']} {r['D']} {r['tag']}\n")
open('../data/zoo_heavy_input.tsv', 'w').writelines(sel)
print(len(sel), 'members for phase ranks')
EOF
nice -n 19 $SAGE_PYTHON analyze.py ../data/zoo_heavy_input.tsv ../data/zoo_heavy.jsonl --heavy
echo FINALDONE
