#!/bin/bash
# k = 4 family (some degree-7 vertex with 4 degree-7 neighbours), case a >= 2: configurations 15, 14, 17, 18
# (root rules as in driver_k34b.sh) with the extra condition --amin 2.
cd "$(dirname "$0")/.."
J=${JOBS:-2}
run() { c=$1; shift; cc=$(printf %03d $c); f=runs/cubes/c${cc}_a2_cubes.jsonl
  python3 code/cubes4.py 41 133 $c /tmp/k4a2 "$@" --amin 2 --jobs $J --timeout ${TMO:-7200} --done $f --log $f >> runs/cubes_c${cc}_a2.out 2>&1; }
run 15
run 14 --p77
run 17 --p77
run 18 --p77 --typea A1 --sat6
