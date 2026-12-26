#!/usr/bin/env python3
"""Check that every case of the proof that ex(41; C4) < 133 has an UNSAT record.
Recomputes the expected list of cubes for every part (same code as the runs) and looks each one up
in the result logs under runs/.  Prints a table and 'ALL CASES UNSAT' if nothing is missing.
usage: python3 code/check_all.py"""
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from enc import configs, build
import cubes2, cubes4

def unsat_ids(path):
    s = set()
    if os.path.exists(path):
        for l in open(path):
            l = l.strip()
            if not l: continue
            r = json.loads(l)
            if r['result'] == 'UNSAT': s.add(r['cube'])
            if r['result'] == 'SAT': print('!!! SAT record in', path, r)
    return s

def cubes2_vectors(cfg_i):
    cfg = configs(41, 133)[cfg_i]
    cnf, info, E, nb, blocks, Rv = build(41, 133, cfg, unitsym=False)
    r = cfg['r']; dmin = info['dmin']
    total = 2*133 - 41*dmin - (r - dmin) - sum(d - dmin for d, _ in nb)
    k = sum(1 for d, _ in nb if d == r)
    return cubes2.count_vectors(nb, blocks, Rv, total, k, r)

def jobs4(ci, rmax=None, mrange=None):
    cubes4.RMAX = rmax; cubes4.MRANGE = mrange
    out = cubes4.make_jobs(41, 133, ci)
    cubes4.RMAX = None; cubes4.MRANGE = None
    return [j for j, _ in out[-2]]

# hard cubes finished by lookahead splitting (code/cc.py) whose leaves were checked to cover the cube
# (code/cc_check.py, runs/cc/verified.jsonl)
def cc_ok(family, cfg=None):
    s = set()
    if os.path.exists('runs/cc/verified.jsonl'):
        for l in open('runs/cc/verified.jsonl'):
            r = json.loads(l)
            if r['family'] == family and r['cover'] == 'OK' and (cfg is None or r['cfg'] == cfg): s.add(r['cube'])
    return s

rows = []; missing_total = 0
def report(name, expected, have):
    global missing_total
    miss = [x for x in expected if x not in have]
    missing_total += len(miss)
    rows.append((name, len(expected), len(expected) - len(miss), miss[:5]))

# configurations solved whole (pass 1)
whole = set()
for l in open('runs/n41e133_pass1.jsonl'):
    r = json.loads(l)
    if r['result'] == 'UNSAT': whole.add(r['idx'])
for c in (0, 1, 2, 3, 4, 6, 7, 8, 9):
    report(f'config {c} (whole)', [c], whole)
# config 5: cubes2 vectors, vector 77 split on rows 0,1
v5 = cubes2_vectors(5)
have5 = unsat_ids('runs/cubes/c005_cubes.jsonl')
sub77 = unsat_ids('runs/cubes/c005_q77_subcubes.jsonl')
exp5 = [j for j in range(len(v5)) if j != 77]
report('config 5 (cubes)', exp5, have5)
# the row split of vector 77 produced 31 sub-cubes (cubes2.py 41 133 5 OUT --only 77 --rows 0,1 --list)
report('config 5 vector 77 (row split, 31 sub-cubes)', [7700000 + q for q in range(31)], sub77)
for c in (10, 11):
    report(f'config {c} (cubes)', list(range(len(cubes2_vectors(c)))), unsat_ids(f'runs/cubes/c{c:03d}_cubes.jsonl'))
report('config 12 (cubes)', jobs4(12), unsat_ids('runs/cubes/c012_cubes.jsonl'))
# configurations 14, 15, 17 (k = 4): every cube refuted (no extra condition)
for c in (14, 15, 17):
    report(f'config {c} (cubes)', jobs4(c), unsat_ids(f'runs/cubes/c{c:03d}_cubes.jsonl'))
# configuration 18 (k = 4), case a >= 1: refuted plainly or with --amin 1
report('config 18 (cubes, case a >= 1)', jobs4(18), unsat_ids('runs/cubes/c018_cubes.jsonl') | unsat_ids('runs/cubes/c018_a1_cubes.jsonl') | cc_ok('c018a1', 18))
# configurations 13, 16 (k = 3): case a >= 2 (every degree-6 vertex has >= 2 degree-6 neighbours).
# A cube counts if it was refuted without the condition (c0xx_cubes) or with --amin 2 (c0xx_a2_cubes).
for c in (13, 16):
    have = unsat_ids(f'runs/cubes/c{c:03d}_cubes.jsonl') | unsat_ids(f'runs/cubes/c{c:03d}_a2_cubes.jsonl')
    report(f'config {c} (cubes, case a >= 2)', jobs4(c), have)
# k <= 3 (every degree-7 vertex has <= 3 degree-7 neighbours), a <= 1: root = degree-6 vertex with the
# fewest (a) degree-6 neighbours, most triangles on ties (d6_root.py --J 3 --tmax)
import d6_root
cf3, _ = d6_root.configs(41, 133, 3)
d6have = set()
for l in open('runs/D6/d6_J3.jsonl'):
    r = json.loads(l)
    if r['result'] == 'UNSAT' and r['tmax'] and r['J'] == 3: d6have.add((r['cfg'], r['cube']))
    if r['result'] == 'SAT': print('!!! SAT record', r)
for ci_ in range(len(cf3)):
    d6have |= {(ci_, c_) for c_ in cc_ok('J3', ci_)}
for ci, cfg in enumerate(cf3):
    if cfg['a'] > 1: continue
    nb_ = []
    for (x, z) in cfg['pairs']:
        i = len(nb_); nb_.append((x, i + 1)); nb_.append((z, i))
    for d in cfg['singles']: nb_.append((d, None))
    blocks_ = []; fid = 0
    for d, p in nb_:
        sz = d - 1 - (1 if p is not None else 0); blocks_.append(list(range(fid, fid + sz))); fid += sz
    st_ = dict(nb=nb_, blocks=blocks_, Rv=list(range(fid, 34)), J=3, D=7, exu=[d - 6 for d, _ in nb_],
               nDF=20 - sum(d - 6 for d, _ in nb_))
    vecs = d6_root.count_vectors(st_)
    report(f'k <= 3, a <= 1: degree-6 root config {ci}', [(ci, j) for j in range(len(vecs))], d6have)
# maximum degree 8 (m = number of degree-8 vertices; K = largest number of degree-7 neighbours of a degree-7 vertex)
all19 = jobs4(19)
cubes4.MRANGE = None; cubes4.RMAX = None
twos = {}
out = cubes4.make_jobs(41, 133, 19)
for j, pats in out[-2]:
    twos[j] = sum(1 for p in pats for x in p if x == 2)
p1 = [j for j in all19 if twos[j] >= 3]
p2 = [10*j + K for j in all19 if twos[j] <= 2 for K in (0, 1, 2)]
report('Delta 8, part 1 (m >= 4)', p1, unsat_ids('runs/cubes/c019_cubes.jsonl'))
report('Delta 8, part 2 (m <= 3, K <= 2)', p2, unsat_ids('runs/cubes/c019_js_cubes.jsonl'))
# part 3 (m <= 3, K in {3,4}), case a >= 1: degree-7 root cubes (refuted plainly or with --amin 1)
for c in (10, 12, 13, 14, 15, 16, 17, 18):
    have = unsat_ids(f'runs/cubes/d8v_c{c:03d}_cubes.jsonl') | unsat_ids(f'runs/cubes/d8v_c{c:03d}_a1_cubes.jsonl') | cc_ok('d8v_a1', c)
    report(f'Delta 8, part 3, config {c} (case a >= 1)', jobs4(c, rmax=8, mrange=(1, 3)), have)
# part 3, case a = 0: degree-6 root with degrees up to 8 (d8_root.py --tmax --mmin 1 --mmax 3)
import d8_root
d8have = set()
if os.path.exists('runs/D8/d8r.jsonl'):
    for l in open('runs/D8/d8r.jsonl'):
        r = json.loads(l)
        if r['result'] == 'SAT': print('!!! SAT record', r)
        if r['result'] == 'UNSAT' and r['tmax'] and r['mmin'] == 1 and r['mmax'] == 3 and r['J'] == 4:
            d8have.add((r['cfg'], r['cube']))
for ci, cfg in enumerate(d8_root.configs(41, 133)):
    if cfg['a'] != 0: continue
    nb_ = []
    for (x, z) in cfg['pairs']:
        i = len(nb_); nb_.append((x, i + 1)); nb_.append((z, i))
    for d in cfg['singles']: nb_.append((d, None))
    blocks_ = []; fid = 0
    for d, p in nb_:
        sz = d - 1 - (1 if p is not None else 0); blocks_.append(list(range(fid, fid + sz))); fid += sz
    exu_ = [d - 6 for d, _ in nb_]
    st_ = dict(nb=nb_, blocks=blocks_, Rv=list(range(fid, 34)), J=4, D1=7, D2=8, dmin=6, tight=True,
               exF=20 - sum(exu_), m0=sum(1 for d, _ in nb_ if d == 8), mmin=1, mmax=3)
    vecs = d8_root.count_vectors(st_)
    report(f'Delta 8, part 3, a = 0: degree-6 root config {ci}', [(ci, j) for j in range(len(vecs))], d8have)
# maximum degree 7, case a = 0 (a saturated degree-6 vertex), any k: d6_root.py --J 4 --tmax, configurations with a = 0
cf4, _ = d6_root.configs(41, 133, 4)
d64 = set()
if os.path.exists('runs/D6/d6_J4.jsonl'):
    for l in open('runs/D6/d6_J4.jsonl'):
        r = json.loads(l)
        if r['result'] == 'SAT': print('!!! SAT record', r)
        if r['result'] == 'UNSAT' and r['tmax'] and r['J'] == 4: d64.add((r['cfg'], r['cube']))
for ci, cfg in enumerate(cf4):
    if cfg['a'] != 0: continue
    nb_ = []
    for (x, z) in cfg['pairs']:
        i = len(nb_); nb_.append((x, i + 1)); nb_.append((z, i))
    for d in cfg['singles']: nb_.append((d, None))
    blocks_ = []; fid = 0
    for d, p in nb_:
        sz = d - 1 - (1 if p is not None else 0); blocks_.append(list(range(fid, fid + sz))); fid += sz
    st_ = dict(nb=nb_, blocks=blocks_, Rv=list(range(fid, 34)), J=4, D=7, exu=[d - 6 for d, _ in nb_],
               nDF=20 - sum(d - 6 for d, _ in nb_))
    report(f'Delta 7, a = 0, d6 root config {ci} (J=4)', [(ci, j) for j in range(len(d6_root.count_vectors(st_)))], d64)
w = max(len(r[0]) for r in rows)
for name, n, ok, miss in rows:
    print(f'{name:<{w}}  {ok:>6} / {n:<6}' + ('' if ok == n else f'  missing e.g. {miss}'))
print('ALL CASES UNSAT' if missing_total == 0 else f'{missing_total} cases missing')
