#!/usr/bin/env python3
"""Run all root configurations for (n, e). Writes CNFs, runs a SAT solver, logs results.
usage: run.py n e outdir [--solver kissat|cadical] [--timeout s] [--proof] [--jobs k] [--only i,j]"""
import sys, os, json, time, subprocess, argparse, itertools
from concurrent.futures import ProcessPoolExecutor
from functools import partial
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enc import build, configs
from exvals import EX

SOLV = os.path.expanduser('~/tools')

def check_model(n, e, cfg, model, E, nb, blocks, Rv):
    """rebuild full graph from model and check C4-free, edge count, max degree."""
    r = cfg['r']; nF = n - 1 - r
    pos = set(l for l in model if l > 0)
    adj = [set() for _ in range(n)]
    def add(a, b): adj[a].add(b); adj[b].add(a)
    for i in range(r): add(0, 1+i)
    for i, (d, p) in enumerate(nb):
        if p is not None and p > i: add(1+i, 1+p)
        for w in blocks[i]: add(1+i, 1+r+w)
    for a in range(nF):
        for b in range(a+1, nF):
            if E(a, b) in pos: add(1+r+a, 1+r+b)
    m = sum(len(s) for s in adj)//2
    ok = (m == e) and max(len(s) for s in adj) == r
    for a, b in itertools.combinations(range(n), 2):
        if len(adj[a] & adj[b]) > 1: ok = False
    return ok, adj

def g6(adj):
    n = len(adj); bits = []
    for j in range(1, n):
        for i in range(j): bits.append(1 if j in adj[i] else 0)
    while len(bits) % 6: bits.append(0)
    s = chr(63+n)
    for k in range(0, len(bits), 6):
        s += chr(63 + int(''.join(map(str, bits[k:k+6])), 2))
    return s

def solve_one(args, idx, cfg):
    n, e = args.n, args.e
    cnf, info, E, nb, blocks, Rv = build(n, e, cfg)
    base = os.path.join(args.out, f'n{n}e{e}_c{idx:03d}')
    cnf.to_file(base + '.cnf')
    t0 = time.time()
    if args.solver == 'kissat':
        cmd = [SOLV + '/kissat', '-q', base + '.cnf']
        if args.proof: cmd = [SOLV + '/kissat', '-q', '--no-binary', base + '.cnf', base + '.drat']
    else:
        cmd = [SOLV + '/cadical', '-q', base + '.cnf'] + ([base + '.drat'] if args.proof else [])
    try:
        p = subprocess.run(cmd, capture_output=True, text=True, timeout=args.timeout)
        out = p.stdout; code = p.returncode
    except subprocess.TimeoutExpired:
        out = ''; code = -1
    dt = time.time() - t0
    res = {10: 'SAT', 20: 'UNSAT'}.get(code, 'UNKNOWN')
    rec = {'idx': idx, 'cfg': cfg, 'result': res, 'time': round(dt, 2), **info}
    if res == 'SAT':
        model = [int(x) for l in out.splitlines() if l.startswith('v') for x in l.split()[1:]]
        ok, adj = check_model(n, e, cfg, model, E, nb, blocks, Rv)
        rec['model_ok'] = ok; rec['graph6'] = g6(adj)
    if not args.keep and not args.proof:
        os.remove(base + '.cnf')
    return rec

def _job(args, cs, i):
    return solve_one(args, i, cs[i])

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int); ap.add_argument('e', type=int); ap.add_argument('out')
    ap.add_argument('--solver', default='kissat'); ap.add_argument('--timeout', type=float, default=3600)
    ap.add_argument('--proof', action='store_true'); ap.add_argument('--keep', action='store_true')
    ap.add_argument('--jobs', type=int, default=4); ap.add_argument('--only', default=None)
    ap.add_argument('--stop-on-sat', action='store_true')
    args = ap.parse_args()
    os.makedirs(args.out, exist_ok=True)
    cs = configs(args.n, args.e)
    idxs = range(len(cs)) if not args.only else [int(x) for x in args.only.split(',')]
    log = open(os.path.join(args.out, f'n{args.n}e{args.e}.jsonl'), 'a')
    summary = {}
    with ProcessPoolExecutor(args.jobs) as ex:
        for rec in ex.map(partial(_job, args, cs), idxs):
            log.write(json.dumps(rec) + '\n'); log.flush()
            summary[rec['result']] = summary.get(rec['result'], 0) + 1
            print(rec['idx'], rec['result'], rec['time'], rec.get('model_ok', ''), flush=True)
    print('n', args.n, 'e', args.e, 'configs', len(cs), summary)

if __name__ == '__main__':
    main()
