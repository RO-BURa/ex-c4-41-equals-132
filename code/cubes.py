#!/usr/bin/env python3
"""Split one root configuration into cubes by the full F-neighbourhood of F-vertex 0 (first
vertex of block 0), optionally also F-vertex 1.  Cubes are complete case splits over the
row of vertex 0 (every assignment of that row satisfies exactly one cube), so UNSAT of all
cubes = UNSAT of the configuration.  Rows that contradict the fixed constraints are dropped
by unit propagation inside the solver (they come back UNSAT quickly).
usage: cubes.py n e cfg_index outdir [--jobs 4] [--timeout s] [--proof]"""
import sys, os, json, time, subprocess, argparse, itertools
from concurrent.futures import ProcessPoolExecutor
from functools import partial
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enc import build, configs
from pysat.solvers import Solver

SOLV = os.path.expanduser('~/tools')

def row_cubes(cnf, E, nF, v, maxdeg):
    """enumerate all 0/1 rows of vertex v (edges v-x, x != v) consistent with unit propagation"""
    s = Solver(name='cadical153', bootstrap_with=cnf.clauses)
    others = [x for x in range(nF) if x != v]
    cubes = []
    def rec(i, cur, deg):
        if deg > maxdeg: return
        ok, _ = s.propagate(assumptions=cur)
        if not ok: return
        if i == len(others):
            cubes.append(list(cur)); return
        x = others[i]
        rec(i+1, cur + [E(v, x)], deg+1)
        rec(i+1, cur + [-E(v, x)], deg)
    rec(0, [], 0)
    return cubes

def solve_cube(base, proof, timeout, job):
    j, cube = job
    fn = f'{base}_q{j:04d}.cnf'
    with open(base + '.cnf') as f: head = f.readline(); body = f.read()
    p, c, nv, nc = head.split()
    with open(fn, 'w') as f:
        f.write(f'p cnf {nv} {int(nc)+len(cube)}\n'); f.write(body)
        for l in cube: f.write(f'{l} 0\n')
    cmd = [SOLV + '/kissat', '-q', fn] + (['--no-binary', fn[:-4] + '.drat'] if proof else [])
    t0 = time.time()
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout); code = r.returncode; out = r.stdout
    except subprocess.TimeoutExpired:
        code = -1; out = ''
    if not proof: os.remove(fn)
    return {'cube': j, 'lits': cube, 'result': {10: 'SAT', 20: 'UNSAT'}.get(code, 'UNKNOWN'),
            'time': round(time.time() - t0, 2), 'model': out if code == 10 else ''}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int); ap.add_argument('e', type=int); ap.add_argument('cfg', type=int); ap.add_argument('out')
    ap.add_argument('--jobs', type=int, default=4); ap.add_argument('--timeout', type=float, default=36000)
    ap.add_argument('--proof', action='store_true'); ap.add_argument('--rows', type=int, default=1)
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    cfg = configs(a.n, a.e)[a.cfg]
    cnf, info, E, nb, blocks, Rv = build(a.n, a.e, cfg)
    base = os.path.join(a.out, f'n{a.n}e{a.e}_c{a.cfg:03d}')
    cnf.to_file(base + '.cnf')
    cubes = [[]]
    for v in range(a.rows):
        new = []
        for cb in cubes:
            sub = row_cubes(cnf, E, info['nF'], v, cfg['r'])
            # filter with current prefix
            s = Solver(name='cadical153', bootstrap_with=cnf.clauses)
            for q in sub:
                ok, _ = s.propagate(assumptions=cb + q)
                if ok: new.append(cb + q)
        cubes = new
    print('config', a.cfg, cfg, info, 'cubes', len(cubes), flush=True)
    log = open(base + '_cubes.jsonl', 'a')
    t0 = time.time(); summ = {}
    with ProcessPoolExecutor(a.jobs) as ex:
        for rec in ex.map(partial(solve_cube, base, a.proof, a.timeout), list(enumerate(cubes))):
            log.write(json.dumps(rec) + '\n'); log.flush()
            summ[rec['result']] = summ.get(rec['result'], 0) + 1
            print(rec['cube'], rec['result'], rec['time'], flush=True)
    print('done', summ, 'wall', round(time.time() - t0, 1), flush=True)

if __name__ == '__main__':
    main()
