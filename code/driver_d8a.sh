#!/bin/bash
# Maximum degree 8, part 3 (m <= 3, K in {3,4}), split on a = min #degree-6 neighbours of a degree-6 vertex:
#  a >= 2: the part-3 cubes (degree-7 root, F up to degree 8) not yet refuted, with --amin 2;
#  a <= 1: d8_root.py (root = degree-6 vertex with the fewest degree-6 neighbours), every configuration.
cd "$(dirname "$0")/.."
J=${JOBS:-2}
for c in 13 16 17 18; do cc=$(printf %03d $c)
  python3 code/cubes4.py 41 133 $c /tmp/d8a --rmax 8 --mrange 1,3 --p77 --amin 2 --jobs $J --timeout 3600 --done runs/cubes/d8v_c${cc}_cubes.jsonl --log runs/cubes/d8v_c${cc}_a2_cubes.jsonl >> runs/cubes_d8v_c${cc}_a2.out 2>&1
done
