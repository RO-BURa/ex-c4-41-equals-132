#!/bin/bash
# Maximum degree 7, root with k = 3 or 4 degree-7 neighbours: configurations 13, 16 (k = 3) and
# 15, 14, 17, 18 (k = 4), each with the root rules its place in the order allows (see NOTES.md):
#   k = 3, order 10, 12, 13, 16:  13: p77 <= 1, A, sat5   16: p77 = 0, A, sat5
#   k = 4, order 15, 14, 17, 18:  15: -   14: p77 <= 1   17: p77 = 0   18: p77 <= 1, A1, sat6
cd "$(dirname "$0")/.."
J=${JOBS:-3}
run() { c=$1; shift; cc=$(printf %03d $c); f=runs/cubes/c${cc}_cubes.jsonl
  python3 code/cubes4.py 41 133 $c /tmp/cb4 "$@" --jobs $J --timeout ${TMO:-3600} --done $f --log $f >> runs/cubes_c${cc}.out 2>&1; }
run 13 --p77 --typea A --sat5 --far6
run 15
run 14 --p77
run 17 --p77
run 18 --p77 --typea A1 --sat6
run 16 --p77 --typea A --sat5 --far6
