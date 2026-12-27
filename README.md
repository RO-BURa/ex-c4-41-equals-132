# ex(41; C₄) = 132: no 41-vertex C₄-free graph has 133 edges

Calculations and writing were done with the help of AI Assistant (2026-12-25). Korean version: [README.ko.md](README.ko.md).

ex(n; C₄) is the maximum number of edges in an n-vertex graph with no 4-cycle (OEIS A006855).
OEIS gives exact values up to n = 40 (ex(40) = 127, B. McKay 2023) and, for n = 41, only the bounds
132 ≤ ex(41; C₄) ≤ 133 (lower bound B. McKay 2022, upper bound M. Alekseyev 2023).

## Result

Every case of a SAT-based case split is UNSAT, so **no C₄-free graph on 41 vertices has 133 edges**,
and ex(41; C₄) ≤ 132. Together with McKay's lower bound, **ex(41; C₄) = 132**.

The lower bound 132 is taken from the literature (OEIS A006855); no 132-edge graph was rebuilt here.

## Corollary: ex(42; C₄) ≤ 138

Let G be a C₄-free graph with 42 vertices and 139 edges. Deleting any vertex v leaves a C₄-free graph on
41 vertices with 139 − deg(v) edges, so 139 − deg(v) ≤ ex(41; C₄) = 132 and deg(v) ≥ 7. Then the degree sum
is at least 42 · 7 = 294, but it equals 2 · 139 = 278, a contradiction. Hence **ex(42; C₄) ≤ 138**.

This improves the upper bound 139 listed in OEIS A006855 (M. Alekseyev 2023). With McKay's lower bound
(2022), 137 ≤ ex(42; C₄) ≤ 138. Whether a 138-edge graph exists is still open.

## Known values used

ex(38) = 117, ex(39) = 122, ex(40) = 127 (OEIS A006855). See `code/exvals.py` and `EX` in `code/enc.py`.

## Structure of the proof

Let G be a C₄-free graph with 41 vertices and 133 edges (lemma in NOTES.md, section 1). Deleting a vertex and
using ex(40) = 127 gives minimum degree ≥ 6, and the degree sum gives:
- all degrees are 6, 7 or 8, with n₇ + 2n₈ = 20; every neighbour of a degree-8 vertex has degree 6;
- a = the smallest number of degree-6 neighbours of a degree-6 vertex;
- K (or k) = the largest number of degree-7 neighbours of a degree-7 vertex.

The neighbourhood of a chosen root vertex is fixed by a "configuration" (degrees of the root's neighbours and the
triangles at the root); each configuration is split into cubes by the degree counts in each neighbour's block,
with symmetry breaking (lex-leader constraints for interchangeable vertices). Each cube is a CNF solved by kissat.

| Case | Method | Records |
|---|---|---|
| Δ = 8, at least 4 degree-8 vertices | degree-8 root, cubes | runs/cubes/c019_cubes.jsonl |
| Δ = 8, at most 3 degree-8 vertices, K ≤ 2 | degree-8 root + split on K | runs/cubes/c019_js_cubes.jsonl |
| Δ = 8, at most 3 degree-8 vertices, K ∈ {3,4}, a ≥ 1 | degree-7 root, cubes (remaining ones with `--amin 1`) | runs/cubes/d8v_c0xx(_a1)_cubes.jsonl |
| same, a = 0 | degree-6 root (`code/d8_root.py`) | runs/D8/d8r.jsonl |
| Δ = 7, k ≤ 3, a ≥ 2 | degree-7 root, configurations 0–13 and 16 (remaining cubes of 13, 16 with `--amin 2`) | runs/cubes/, runs/n41e133_pass1.jsonl |
| Δ = 7, k ≤ 3, a ≤ 1 | degree-6 root (`code/d6_root.py --J 3 --tmax`) | runs/D6/d6_J3.jsonl |
| Δ = 7, k = 4 | degree-7 root, configurations 14, 15, 17, 18 (remaining cubes of 18 with `--amin 1`) | runs/cubes/c01x(_a1)_cubes.jsonl |
| Δ = 7, a = 0 (complement for configuration 18) | degree-6 root (`code/d6_root.py --J 4`, a = 0 configurations; configuration 2 with `--jex`) | runs/D6/d6_J4.jsonl |
| 18 hard cubes from the rows above | lookahead splitting (`code/cc.py`) + coverage check (`code/cc_check.py`) | runs/cc/verified.jsonl, runs/cc/*.jsonl |

Root-selection rules, encodings and the reasons behind each split are in NOTES.md (Korean), sections 2–6.

## How it was checked

- `python3 code/check_all.py` rebuilds the expected list of cubes of every case with the same code and looks each
  one up in the result logs. Its output (`runs/check_all.out`) ends with `ALL CASES UNSAT`.
- Encodings were tested on known extremal graphs for small n and on hundreds of graphs from independent
  generators (planted solutions must be accepted; with a wrong parameter they must be rejected). NOTES.md 4, 6.3, 6.5.
- The 18 hard cubes were split by lookahead on edge variables; every leaf is UNSAT by kissat or unit propagation,
  and for each cube the CNF plus the negation of all leaves was checked UNSAT (the leaves cover the cube).
  `runs/cc/verified.jsonl` records the SHA-256 of each cube CNF.
- DRAT: 18 sample cubes from 9 different methods were solved with `kissat --no-binary` and all proofs were
  checked by drat-trim (`runs/drat/summary.jsonl`). Proof files are not included; they can be regenerated with
  the same commands (NOTES.md 6.7).

Limits: there is no DRAT proof for the whole case split (hundreds of thousands of cubes), and the result has not
been independently reviewed yet.

## Rerunning

Tools: kissat, cadical, drat-trim, python-sat (Python 3). Driver scripts: `code/driver_*.sh`.
