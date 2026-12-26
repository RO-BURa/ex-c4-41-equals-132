#!/bin/bash
# root = degree-6 vertex with the fewest degree-6 neighbours (d6_root.py), every config, J = ${J:-3}
cd "$(dirname "$0")/.."
J=${J:-3}; JOBS=${JOBS:-2}
nc=$(python3 code/d6_root.py 41 133 -1 /tmp/d6 --J $J | grep -c "^[0-9]")
for ((c=0;c<nc;c++)); do
  python3 code/d6_root.py 41 133 $c /tmp/d6 --J $J --tmax --jobs $JOBS --timeout ${TMO:-7200} --done runs/D6/d6_J${J}.jsonl --log runs/D6/d6_J${J}.jsonl >> runs/D6/d6_J${J}.out 2>&1
done
