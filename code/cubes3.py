#!/usr/bin/env python3
"""(cubes3: same cubes and numbering as cubes2.py, plus lex-leader clauses for the unit swaps
that keep the cube's count vector fixed.)
Cube-and-conquer for one root configuration with r = dmin+1 (degrees dmin or r):
split by how many degree-r vertices lie in each block and in R.  Unit-swap symmetries
(exchanging two interchangeable root neighbours together with their blocks) are broken by
requiring the count vector to be ordered on interchangeable units, instead of by
lex-leader clauses (which are switched off for those swaps; within-block swaps keep their
lex-leader clauses).  The cubes form a complete case split up to that symmetry.
usage: cubes2.py n e cfg outdir [--jobs 4] [--timeout s] [--proof]"""
import sys, os, json, time, subprocess, argparse, itertools
from concurrent.futures import ProcessPoolExecutor
from functools import partial
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enc import build, configs
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

SOLV = os.path.expanduser('~/tools')

def count_vectors(nb, blocks, Rv, total, k, r, mult=1):
    units = []  # groups of interchangeable units: list of lists of block-index tuples
    sizes = [len(B) for B in blocks]
    caps = []
    for i, (d, p) in enumerate(nb):
        c0 = 1 + (1 if (p is not None and nb[p][0] == r) else 0) if d == r else None
        caps.append(min(sizes[i], k - c0) if d == r else mult*sizes[i])
    rng = [range(0, c + 1) for c in caps] + [range(0, mult*len(Rv) + 1)]
    out = []
    for vec in itertools.product(*rng):
        if sum(vec) != total: continue
        ok = True
        # pair-internal swap (equal degrees): c_a >= c_b
        for i, (d, p) in enumerate(nb):
            if p is not None and p > i and nb[p][0] == d and vec[i] < vec[p]: ok = False
        # pair-pair swap: same degree types -> (c_a,c_b) non-increasing lex
        pidx = [i for i, (d, p) in enumerate(nb) if p is not None and p > i]
        for i, j in zip(pidx, pidx[1:]):
            if (nb[i][0], nb[i+1][0]) == (nb[j][0], nb[j+1][0]) and (vec[i], vec[i+1]) < (vec[j], vec[j+1]): ok = False
        sidx = [i for i, (d, p) in enumerate(nb) if p is None]
        for i, j in zip(sidx, sidx[1:]):
            if nb[i][0] == nb[j][0] and vec[i] < vec[j]: ok = False
        if ok: out.append(vec)
    return out

def solve_cube(base, nv0, proof, timeout, job):
    j, cls = job
    fn = f'{base}_q{j:05d}.cnf'
    with open(base + '.cnf') as f:
        head = f.readline(); body = f.read()
    nv = max([nv0] + [abs(l) for c in cls for l in c])
    with open(fn, 'w') as f:
        f.write(f'p cnf {nv} {int(head.split()[3]) + len(cls)}\n'); f.write(body)
        for c in cls: f.write(' '.join(map(str, c)) + ' 0\n')
    cmd = [SOLV + '/' + os.environ.get('CSOLVER', 'kissat'), '-q'] + os.environ.get('CARGS', '').split() + [fn] + ([fn[:-4] + '.drat'] if proof else [])
    if proof and 'kissat' in cmd[0]: cmd.insert(2, '--no-binary')
    t0 = time.time()
    try:
        rr = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout); code = rr.returncode
    except subprocess.TimeoutExpired:
        code = -1
    if code != 20 or not proof:
        if not proof: os.remove(fn)
    return {'cube': j, 'result': {10: 'SAT', 20: 'UNSAT'}.get(code, 'UNKNOWN'), 'time': round(time.time() - t0, 2)}

def stab_lex(vec, nb, blocks, Rv, E, nF, pool):
    """lex-leader clauses (same variable order as enc.build) for the unit swaps that fix vec.
    Sound: the cube formula without symmetry-breaking clauses is invariant under every such
    swap and under the within-block swaps, so the lex-least member of an orbit satisfies all."""
    r = len(nb)
    def unit_swap(i, j):
        m = {}
        for a, b in zip(blocks[i], blocks[j]): m[a] = b; m[b] = a
        return m
    gens = []
    for i, (d, p) in enumerate(nb):
        if p is not None and p > i and nb[p][0] == d and vec[i] == vec[p]:
            gens.append(unit_swap(i, p))
    pidx = [i for i, (d, p) in enumerate(nb) if p is not None and p > i]
    for i, k in zip(pidx, pidx[1:]):
        if (nb[i][0], nb[i+1][0]) == (nb[k][0], nb[k+1][0]) and (vec[i], vec[i+1]) == (vec[k], vec[k+1]):
            m = unit_swap(i, k); m.update(unit_swap(i+1, k+1)); gens.append(m)
    sidx = [i for i, (d, p) in enumerate(nb) if p is None]
    for i, j in zip(sidx, sidx[1:]):
        if nb[i][0] == nb[j][0] and vec[i] == vec[j]:
            gens.append(unit_swap(i, j))
    allpairs = [(a, b) for a in range(nF) for b in range(a+1, nF)]
    cls = []
    for m in gens:
        p = list(range(nF))
        for a, b in m.items(): p[a] = b
        prev = None
        for (a, b) in allpairs:
            x = E(a, b); y = E(p[a], p[b])
            if x == y: continue
            cls.append(([-prev] if prev else []) + [x, -y])
            nxt = pool.id(('slex', id(m), a, b))
            cls.append(([-prev] if prev else []) + [-x, -y, nxt])
            cls.append(([-prev] if prev else []) + [x, y, nxt])
            prev = nxt
    return cls

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int); ap.add_argument('e', type=int); ap.add_argument('cfg', type=int); ap.add_argument('out')
    ap.add_argument('--jobs', type=int, default=4); ap.add_argument('--timeout', type=float, default=36000)
    ap.add_argument('--proof', action='store_true'); ap.add_argument('--list', action='store_true')
    ap.add_argument('--only', default=None, help='comma list of count-vector indices')
    ap.add_argument('--rows', default='', help='comma list of F vertices whose full rows are split on')
    ap.add_argument('--tag', default='')
    ap.add_argument('--nostab', action='store_true', help='skip the stabiliser lex clauses (= cubes2)')
    ap.add_argument('--log', default=None, help='append results here (default: outdir)')
    ap.add_argument('--done', default=None, help='jsonl of earlier runs: cubes already UNSAT there are skipped')
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    cfg = configs(a.n, a.e)[a.cfg]
    cnf, info, E, nb, blocks, Rv = build(a.n, a.e, cfg, unitsym=False)
    r = cfg['r']; dmin = info['dmin']; ge = info['ge']
    assert r in (dmin + 1, dmin + 2)
    # split on the total degree excess (d - dmin) inside each block and in R
    total = 2*a.e - a.n*dmin - (r - dmin) - sum(d - dmin for d, _ in nb)
    k = sum(1 for d, _ in nb if d == r)
    if r == dmin + 1:
        vecs = count_vectors(nb, blocks, Rv, total, k, r)
    else:
        vecs = count_vectors(nb, blocks, Rv, total, 10**9, r, mult=2)
    pool = IDPool(start_from=cnf.nv + 1)
    groups = blocks + [Rv]
    jobs = []
    for j, vec in enumerate(vecs):
        cls = []
        for g, c in zip(groups, vec):
            lits = [ge[(w, kk)] for w in g for kk in range(dmin + 1, r + 1)]
            if not lits:
                continue
            cls += CardEnc.equals(lits, bound=c, vpool=pool, encoding=EncType.seqcounter).clauses
        if not a.nostab: cls += stab_lex(vec, nb, blocks, Rv, E, info['nF'], pool)
        jobs.append((j, cls))
    if a.done and os.path.exists(a.done):
        fin = set()
        for line in open(a.done):
            rr = json.loads(line)
            if rr['result'] == 'UNSAT': fin.add(rr['cube'])
        jobs = [jb for jb in jobs if jb[0] not in fin]
    if a.only is not None:
        keep = set(int(x) for x in a.only.split(','))
        jobs = [jb for jb in jobs if jb[0] in keep]
    if a.rows:
        from pysat.solvers import Solver
        rows = [int(x) for x in a.rows.split(',')]
        nF = info['nF']
        newjobs = []; sub = {}
        for (j, cls) in jobs:
            s_ = Solver(name='cadical153', bootstrap_with=cnf.clauses + cls)
            cur_list = [[]]
            for v in rows:
                nxt = []
                others = [x for x in range(nF) if x != v]
                for pre in cur_list:
                    def rec(i, cur, deg):
                        if deg > r: return
                        ok, _ = s_.propagate(assumptions=cur)
                        if not ok: return
                        if i == len(others): nxt.append(cur); return
                        x = others[i]
                        rec(i+1, cur + [E(v, x)], deg+1); rec(i+1, cur + [-E(v, x)], deg)
                    rec(0, list(pre), 0)
                cur_list = nxt
            for q, lits in enumerate(cur_list):
                jid = j*100000 + q
                newjobs.append((jid, cls + [[l] for l in lits])); sub[jid] = (j, q)
        jobs = newjobs
        vecs = {jb[0]: (vecs[sub[jb[0]][0]], sub[jb[0]][1]) for jb in jobs} if False else vecs
    base = os.path.join(a.out, f'n{a.n}e{a.e}_c{a.cfg:03d}{a.tag}')
    cnf.to_file(base + '.cnf')
    json.dump({'cfg': cfg, 'vectors': vecs}, open(base + '_vectors.json', 'w'))
    print('config', a.cfg, cfg, 'cubes', len(jobs), flush=True)
    if a.list: return
    log = open(a.log if a.log else base + '_cubes2.jsonl', 'a')
    summ = {}; t0 = time.time()
    from concurrent.futures import as_completed
    with ProcessPoolExecutor(a.jobs) as ex:
        futs = [ex.submit(solve_cube, base, cnf.nv, a.proof, a.timeout, jb) for jb in jobs]
        for fu in as_completed(futs):
            rec = fu.result()
            rec['vec'] = vecs[rec['cube'] // 100000] if a.rows else vecs[rec['cube']]
            log.write(json.dumps(rec) + '\n'); log.flush()
            summ[rec['result']] = summ.get(rec['result'], 0) + 1
            print(rec['cube'], rec['vec'], rec['result'], rec['time'], flush=True)
    print('done', summ, 'wall', round(time.time() - t0, 1), flush=True)

if __name__ == '__main__':
    main()
