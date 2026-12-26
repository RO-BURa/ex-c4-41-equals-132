#!/bin/bash
# Maximum degree 8 (configuration 19 = root of degree 8), split into three parts:
#  1. root of degree 8, at least 3 further degree-8 vertices (m >= 4): all sub-cubes;
#  2. root of degree 8, m <= 3, and K <= 2 (K = largest number of degree-7 neighbours of a degree-7 vertex);
#  3. m <= 3 and K in {3,4}: root = a degree-7 vertex with K degree-7 neighbours (configurations 10, 12..18
#     with F degrees up to 8 and 1..3 degree-8 vertices).
cd "$(dirname "$0")/.."
J=${JOBS:-2}
python3 code/cubes4.py 41 133 19 /tmp/d8a --mrange 3,99 --jobs $J --timeout 3600 --done runs/cubes/c019_cubes.jsonl --log runs/cubes/c019_cubes.jsonl >> runs/cubes_c019.out 2>&1
python3 code/cubes4.py 41 133 19 /tmp/d8b --mrange 0,2 --jsplit --jk 0,1,2 --jobs $J --timeout 3600 --done runs/cubes/c019_js_cubes.jsonl --log runs/cubes/c019_js_cubes.jsonl >> runs/cubes_c019_js.out 2>&1
for c in 10 12 13 14 15 16 17 18; do
  cc=$(printf %03d $c)
  python3 code/cubes4.py 41 133 $c /tmp/d8c --rmax 8 --mrange 1,3 --p77 --jobs $J --timeout 3600 --done runs/cubes/d8v_c${cc}_cubes.jsonl --log runs/cubes/d8v_c${cc}_cubes.jsonl >> runs/cubes_d8v_c${cc}.out 2>&1
done
