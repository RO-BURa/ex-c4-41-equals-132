#!/bin/bash
# Run the cubes of the given root configurations with cubes4.py, one configuration after another.
# Results go to runs/cubes/cXXX_cubes.jsonl (cube ids agree with cubes2.py for r = dmin+1);
# cubes already UNSAT there are skipped, so the script can be stopped and restarted.
cd "$(dirname "$0")/.."
for c in "$@"; do
  cc=$(printf %03d $c)
  f=runs/cubes/c${cc}_cubes.jsonl
  python3 code/cubes4.py 41 133 $c /tmp/cb4 ${V4ARGS} --jobs ${JOBS:-4} --timeout ${TMO:-3600} --done $f --log $f >> runs/cubes_c${cc}.out 2>&1
done
