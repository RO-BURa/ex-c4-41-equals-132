#!/bin/bash
# Check that cubes4.py gives the same per-count-vector result as cubes2.py (all configurations of n e).
cd "$(dirname "$0")/.."
n=$1; e=$2; out=runs/validation_cubes4; mkdir -p $out
nc=$(python3 -c "import sys; sys.path.insert(0,'code'); from enc import configs; print(len(configs($n,$e)))")
for ((c=0;c<nc;c++)); do
  [ -s $out/n${n}e${e}_c${c}_v2.jsonl ] || python3 code/cubes2.py $n $e $c /tmp/val2 --jobs 2 --timeout 600 --log $out/n${n}e${e}_c${c}_v2.jsonl > /dev/null 2>&1
  python3 code/cubes4.py $n $e $c /tmp/val4 ${V4ARGS} --jobs 2 --timeout 600 --log $out/n${n}e${e}_c${c}_v4${V4TAG}.jsonl > /dev/null 2>&1
done
python3 - $n $e <<'PY'
import json, sys, glob
n, e = sys.argv[1], sys.argv[2]
bad = tot = sat = 0
for f2 in sorted(glob.glob(f'runs/validation_cubes4/n{n}e{e}_c*_v2.jsonl')):
    a = {}
    for l in open(f2):
        r = json.loads(l); a[r['cube']] = r['result']
    b = {}
    for l in open(f2.replace('_v2', '_v4' + __import__('os').environ.get('V4TAG', ''))):
        r = json.loads(l); k = r['cube'] if r['cube'] in a and len(a) == len(a) else r['cube']
        key = tuple(r['vec'])
        b.setdefault(key, []).append(r['result'])
    va = {}
    for l in open(f2):
        r = json.loads(l); va[tuple(r['vec'])] = r['result']
    for key, res in va.items():
        tot += 1; sat += res == 'SAT'
        rb = 'SAT' if 'SAT' in b.get(key, []) else ('UNSAT' if b.get(key) and all(x == 'UNSAT' for x in b[key]) else 'UNKNOWN')
        if rb != res: bad += 1; print('MISMATCH', f2, key, res, b.get(key))
print(n, e, 'vectors', tot, 'SAT vectors', sat, 'mismatches', bad)
PY
