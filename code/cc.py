# cube-and-conquer for one hard cube CNF: lookahead split on F-edge variables, kissat per sub-cube,
# sub-cubes that time out are split again. Log: one JSON line per leaf (cube = list of literals).
import sys, json, subprocess, time, os
from concurrent.futures import ThreadPoolExecutor
from pysat.formula import CNF
from pysat.solvers import Solver
cnf_path, vars_path, log_path = sys.argv[1], sys.argv[2], sys.argv[3]
depth0 = int(os.environ.get('D0', 6)); depth1 = int(os.environ.get('D1', 4))
T = int(os.environ.get('T', 1200)); JOBS = int(os.environ.get('JOBS', 3))
# resume: sub-cubes already solved by kissat (same deterministic split) are taken from the log
KNOWN = {}
if os.path.exists(log_path):
    for l_ in open(log_path):
        r_ = json.loads(l_)
        if r_.get('how') == 'kissat' and r_['result'] in ('UNSAT', 'UNKNOWN'):
            k_ = tuple(r_['cube'])
            if KNOWN.get(k_) != 'UNSAT': KNOWN[k_] = r_['result']
cands = json.load(open(vars_path))
with open(cnf_path) as f:
    hdr = f.readline().split(); body = f.read()
nv, nc = int(hdr[2]), int(hdr[3])
f_ = CNF(from_string='p cnf %d %d\n' % (nv, nc) + body)
S = Solver(name='cadical153', bootstrap_with=f_.clauses)
LOG = open(log_path, 'a')
def logw(r): LOG.write(json.dumps(r) + '\n'); LOG.flush()
def split(root, depth):
    out = []
    def rec(assum, d):
        ok, base = S.propagate(assumptions=assum)
        if not ok: logw({'cube': assum, 'result': 'UNSAT', 'how': 'up'}); return
        if d == 0: out.append(assum); return
        bs = set(abs(l) for l in base) | set(abs(l) for l in assum)
        best = None
        for x in cands:
            if x in bs: continue
            okp, pp = S.propagate(assumptions=assum + [x]); okn, pn = S.propagate(assumptions=assum + [-x])
            if not okp and not okn:
                logw({'cube': assum, 'result': 'UNSAT', 'how': 'up2', 'x': x}); return
            if not okp: logw({'cube': assum + [x], 'result': 'UNSAT', 'how': 'up'}); return rec(assum + [-x], d)
            if not okn: logw({'cube': assum + [-x], 'result': 'UNSAT', 'how': 'up'}); return rec(assum + [x], d)
            sc = (len(pp) - len(base) + 1) * (len(pn) - len(base) + 1)
            if best is None or sc > best[0]: best = (sc, x)
        if best is None: out.append(assum); return
        rec(assum + [best[1]], d - 1); rec(assum + [-best[1]], d - 1)
    rec(list(root), depth)
    return out
tag = os.path.basename(cnf_path)[:-4]
def solve(c):
    if tuple(c) in KNOWN: return c, KNOWN[tuple(c)]
    fn = f'/tmp/w/sp/run_{tag}_{abs(hash(tuple(c))) % 10**10}.cnf'
    with open(fn, 'w') as f:
        f.write(f'p cnf {nv} {nc + len(c)}\n'); f.write(body)
        for l in c: f.write(f'{l} 0\n')
    t0 = time.time()
    try: code = subprocess.run(['/root/tools/kissat', '-q', fn], capture_output=True, timeout=T).returncode
    except subprocess.TimeoutExpired: code = -1
    os.remove(fn)
    res = {10: 'SAT', 20: 'UNSAT'}.get(code, 'UNKNOWN')
    r = {'cube': c, 'result': res, 'how': 'kissat', 'time': round(time.time() - t0, 1)}
    logw(r); print(len(c), res, r['time'], flush=True)
    return c, res
ROOTS = json.loads(os.environ['ROOTS']) if 'ROOTS' in os.environ else [[]]
todo = [c2 for r_ in ROOTS for c2 in split(r_, depth0)]
print(tag, 'level0 cubes', len(todo), flush=True)
sat = False
while todo:
    with ThreadPoolExecutor(JOBS) as ex:
        res = list(ex.map(solve, todo))
    if any(r == 'SAT' for _, r in res): sat = True; break
    unk = [c for c, r in res if r == 'UNKNOWN']
    todo = [c2 for c in unk for c2 in split(c, depth1)]
    print(tag, 'resplit', len(unk), '->', len(todo), flush=True)
print(tag, 'FINISHED', 'SAT' if sat else 'ALL UNSAT', flush=True)
