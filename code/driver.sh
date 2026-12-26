#!/bin/bash
# Run the count-vector cubes of the given root configurations one after another.
# Results are appended to runs/cubes/cXXX_cubes.jsonl; cubes already UNSAT there are skipped,
# so the script can be stopped and restarted at any time.
cd "$(dirname "$0")/.."
for c in "$@"; do
  cc=$(printf %03d $c)
  f=runs/cubes/c${cc}_cubes.jsonl
  python3 code/cubes2.py 41 133 $c /tmp/cbx --jobs ${JOBS:-4} --timeout ${TMO:-3600} --done $f --log $f >> runs/cubes_c${cc}.out 2>&1
done
