#!/bin/bash
# Same as driver_k34.sh for the configurations after 13 (run alongside the end of configuration 13).
cd "$(dirname "$0")/.."
J=${JOBS:-2}
run() { c=$1; shift; cc=$(printf %03d $c); f=runs/cubes/c${cc}_cubes.jsonl
  python3 code/cubes4.py 41 133 $c /tmp/cb4b "$@" --jobs $J --timeout ${TMO:-3600} --done $f --log $f >> runs/cubes_c${cc}.out 2>&1; }
run 16 --p77 --typea A --sat5 --far6
run 15
run 14 --p77
run 17 --p77
run 18 --p77 --typea A1 --sat6
