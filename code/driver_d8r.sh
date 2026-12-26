#!/bin/bash
# a <= 1 part of maximum degree 8, part 3: d8_root.py for the configurations given as arguments
cd "$(dirname "$0")/.."
for c in "$@"; do
  python3 code/d8_root.py 41 133 $c /tmp/d8root_$1 --tmax --mmin 1 --mmax 3 --jobs ${JOBS:-2} --timeout ${TMO:-7200} --done runs/D8/d8r.jsonl --log runs/D8/d8r.jsonl >> runs/D8/d8r_$1.out 2>&1
done
