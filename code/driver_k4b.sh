#!/bin/bash
# k = 4 family, configuration 18, split on a: a >= 1 -> unfinished cubes with --amin 1; a = 0 -> d6_root --J 4 configs 0..2
cd "$(dirname "$0")/.."
SHUF=1 python3 code/cubes4.py 41 133 18 /tmp/k4b --p77 --typea A1 --sat6 --amin 1 --jobs ${JOBS:-2} --timeout 7200 --done runs/cubes/c018_cubes.jsonl --log runs/cubes/c018_a1_cubes.jsonl >> runs/cubes_c018_a1.out 2>&1
for c in 2 0 1; do
  python3 code/d6_root.py 41 133 $c /tmp/k4b6 --J 4 --tmax --jobs ${JOBS:-2} --timeout 7200 --done runs/D6/d6_J4.jsonl --log runs/D6/d6_J4.jsonl >> runs/D6/d6_J4.out 2>&1
done
