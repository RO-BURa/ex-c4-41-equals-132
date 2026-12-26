#!/bin/bash
# Restart of the remaining configuration 13 cubes with the sixth rule (far rule after the saturated rule).
cd "$(dirname "$0")/.."
f=runs/cubes/c013_cubes.jsonl
python3 code/cubes4.py 41 133 13 /tmp/cb4 --p77 --typea A --sat5 --far6 --jobs ${JOBS:-3} --timeout ${TMO:-3600} --done $f --log $f >> runs/cubes_c013.out 2>&1
