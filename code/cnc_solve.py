#!/usr/bin/env python3
"""Solve a CNF by cube-and-conquer with cubes from march_cu (icnf file, lines "a l1 l2 ... 0").
Every cube is solved by kissat on the CNF plus the cube literals as unit clauses.
The cubes of march_cu cover all assignments (its search tree), so: all cubes UNSAT => CNF UNSAT.
usage: cnc_solve.py cnf icnf [--jobs 3] [--timeout s] [--log f]"""
import sys, os, json, time, subprocess, argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
SOLV = os.path.expanduser('~/tools/kissat')

def run(args):
    cnf, i, lits, timeout, tmp = args
    fn = f'{tmp}/c{i:06d}.cnf'
    with open(cnf) as f:
        head = f.readline().split(); body = f.read()
    with open(fn, 'w') as f:
        f.write(f'p cnf {head[2]} {int(head[3]) + len(lits)}\n'); f.write(body)
        for l in lits: f.write(f'{l} 0\n')
    t0 = time.time()
    try:
        code = subprocess.run([SOLV, '-q', fn], capture_output=True, timeout=timeout).returncode
    except subprocess.TimeoutExpired:
        code = -1
    os.remove(fn)
    return {'i': i, 'result': {10: 'SAT', 20: 'UNSAT'}.get(code, 'UNKNOWN'), 'time': round(time.time() - t0, 2)}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cnf'); ap.add_argument('icnf')
    ap.add_argument('--jobs', type=int, default=3); ap.add_argument('--timeout', type=float, default=36000)
    ap.add_argument('--log', default=None); ap.add_argument('--tmp', default='/tmp/cnc_work')
    a = ap.parse_args()
    os.makedirs(a.tmp, exist_ok=True)
    cubes = []
    for line in open(a.icnf):
        if line.startswith('a '):
            cubes.append([int(x) for x in line.split()[1:-1]])
    t0 = time.time(); summ = {}; tot = 0
    log = open(a.log, 'a') if a.log else None
    with ProcessPoolExecutor(a.jobs) as ex:
        futs = [ex.submit(run, (a.cnf, i, c, a.timeout, a.tmp)) for i, c in enumerate(cubes)]
        for fu in as_completed(futs):
            r = fu.result(); summ[r['result']] = summ.get(r['result'], 0) + 1; tot += r['time']
            if log: log.write(json.dumps(r) + '\n'); log.flush()
            if r['result'] != 'UNSAT': print(r, flush=True)
    print('cubes', len(cubes), summ, 'cpu', round(tot, 1), 'wall', round(time.time() - t0, 1), flush=True)

if __name__ == '__main__':
    main()
