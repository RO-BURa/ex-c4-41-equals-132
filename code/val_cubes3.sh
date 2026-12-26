#!/bin/bash
# Check that cubes3.py (extra stabiliser lex-leader clauses) gives the same per-cube result as cubes2.py.
# usage: val_cubes3.sh n e   (runs every configuration)
cd "$(dirname "$0")/.."
n=$1; e=$2; out=runs/validation_cubes3
nc=$(python3 -c "import sys; sys.path.insert(0,'code'); from enc import configs; print(len(configs($n,$e)))")
for ((c=0;c<nc;c++)); do
  for v in 2 3; do
    python3 code/cubes$v.py $n $e $c /tmp/val$v --jobs 2 --timeout 600 --log $out/n${n}e${e}_c${c}_v$v.jsonl > /dev/null 2>&1
  done
done
python3 - $n $e <<'PY'
import json, sys, glob
n, e = sys.argv[1], sys.argv[2]
bad = 0; tot = 0; sat = 0
for f2 in sorted(glob.glob(f'runs/validation_cubes3/n{n}e{e}_c*_v2.jsonl')):
    a = {json.loads(l)['cube']: json.loads(l)['result'] for l in open(f2)}
    b = {json.loads(l)['cube']: json.loads(l)['result'] for l in open(f2.replace('_v2', '_v3'))}
    for k in a:
        tot += 1; sat += a[k] == 'SAT'
        if a[k] != b.get(k): bad += 1; print('MISMATCH', f2, k, a[k], b.get(k))
print(n, e, 'cubes', tot, 'SAT cubes', sat, 'mismatches', bad)
PY
