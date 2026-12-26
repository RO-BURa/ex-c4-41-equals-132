#!/bin/bash
# k <= 3 family, case a >= 2 (every degree-6 vertex has >= 2 degree-6 neighbours): unfinished cubes of
# configurations 13 and 16 with the extra global condition --amin 2 (old root rules unchanged).
cd "$(dirname "$0")/.."
python3 code/cubes4.py 41 133 13 /tmp/a2c --p77 --typea A --sat5 --far6 --amin 2 --jobs ${JOBS:-2} --timeout 7200 --done runs/cubes/c013_cubes.jsonl --log runs/cubes/c013_a2_cubes.jsonl >> runs/cubes_c013_a2.out 2>&1
python3 code/cubes4.py 41 133 16 /tmp/a2c --p77 --typea A --sat5 --far6 --amin 2 --jobs ${JOBS:-2} --timeout 7200 --done runs/cubes/c016_cubes.jsonl --log runs/cubes/c016_a2_cubes.jsonl >> runs/cubes_c016_a2.out 2>&1
