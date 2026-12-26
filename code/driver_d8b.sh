#!/bin/bash
# Maximum degree 8, part 3, case a >= 1: part-3 cubes not refuted plainly, rerun with --amin 1
# (log d8v_c0xx_a1_cubes.jsonl).  Cubes that timed out before are run last with a long timeout.
# Case a = 0 is d8_root.py (driver_d8r.sh 0 1 3 4).
cd "$(dirname "$0")/.."
J=${JOBS:-3}
run() { c=$1; shift; cc=$(printf %03d $c)
  SHUF=1 python3 code/cubes4.py 41 133 $c /tmp/d8b --rmax 8 --mrange 1,3 --p77 --amin 1 --jobs $J "$@" --log runs/cubes/d8v_c${cc}_a1_cubes.jsonl >> runs/cubes_d8v_c${cc}_a1.out 2>&1; }
run 16 --timeout 3600 --ids $(cat /tmp/w/c16rest.txt)
run 17 --timeout 3600 --done runs/cubes/d8v_c017_cubes.jsonl
run 16 --timeout 30000 --ids $(cat /tmp/w/c16unk.txt)
run 13 --timeout 30000 --done runs/cubes/d8v_c013_cubes.jsonl
