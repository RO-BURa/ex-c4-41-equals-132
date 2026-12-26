#!/usr/bin/env python3
"""Case S: the graph has a saturated vertex y of degree dmin (all neighbours of degree D = dmin+1).

Setting: n, e with dmin = e - ex(n-1) and maximum degree D = dmin + 1 (no vertex of degree dmin+2),
every degree-D vertex has at most J neighbours of degree D (J = 3 by default: the k <= 3 family).
Root = y.  N(y) = u_1..u_dmin, all of degree D; N(y) spans a matching of t edges (t = #triangles at y).
F = second neighbourhood (blocks B_i, |B_i| = D-1 for a single u_i, D-2 for a matched one),
R = vertices at distance >= 3 from y.

Constraints (all consequences of C4-freeness, the degree window, e = given, n = given):
  * no edge between B_i and B_j when u_i ~ u_j; every vertex has <= 1 neighbour in each block;
  * C4-free inside F u R;  degrees in [dmin, D];  number of degree-D vertices fixed;  #edges fixed;
  * every degree-D vertex has <= J degree-D neighbours;
  * counting bound for every vertex x:  sum_{z in N(x)} (d_z - 1) - 2 t(x) <= n - 1 - d_x;
  * triangle deletion: d_a + d_b + d_c - 3 >= e - ex(n-3) for every triangle;
  * optional root rule (--tmax): y has the most triangles among saturated degree-dmin vertices.
Cubes: number of degree-D vertices in every block and in R (degrees inside a group sorted,
same-degree swaps broken by lex-leader on the edge variables; interchangeable units ordered by counts).
"""
import sys, os, json, time, itertools, argparse, subprocess
from concurrent.futures import ProcessPoolExecutor, as_completed
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enc import EX

SOLV = os.path.expanduser('~/tools')


def build(n, e, t, J, tmax):
    dmin = e - EX[n - 1]
    D = dmin + 1
    r = dmin                      # root degree
    assert 2 * t <= r
    nb = []                       # (degree, mate index or None)
    for i in range(t):
        nb.append((D, 2 * i + 1)); nb.append((D, 2 * i))
    for i in range(r - 2 * t):
        nb.append((D, None))
    blocks = []; fid = 0
    for d, p in nb:
        sz = d - 1 - (1 if p is not None else 0)
        blocks.append(list(range(fid, fid + sz))); fid += sz
    nF = n - 1 - r
    Rv = list(range(fid, nF))
    blk = {w: i for i, B in enumerate(blocks) for w in B}
    pool = IDPool()
    def E(a, b):
        if a > b: a, b = b, a
        return pool.id(('e', a, b))
    allpairs = [(a, b) for a in range(nF) for b in range(a + 1, nF)]
    for a, b in allpairs: E(a, b)
    cnf = CNF()
    # blocks of adjacent root neighbours: no edges (4-cycle y? no: u_i-a-b-u_j-u_i)
    for a, b in allpairs:
        if a in blk and b in blk and nb[blk[a]][1] == blk[b]:
            cnf.append([-E(a, b)])
    # every vertex has at most one neighbour in each block (other than itself)
    for x in range(nF):
        for B in blocks:
            Bx = [w for w in B if w != x]
            for w1, w2 in itertools.combinations(Bx, 2):
                cnf.append([-E(x, w1), -E(x, w2)])
    # C4-free inside F
    for a, b, c, d in itertools.combinations(range(nF), 4):
        for (p, q, s, u) in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
            cnf.append([-E(p, q), -E(q, s), -E(s, u), -E(u, p)])
    # degrees: deg_G(w) = deg_F(w) + [w in a block]
    off = {w: (1 if w in blk else 0) for w in range(nF)}
    g = {}   # g[w] <-> deg_G(w) = D
    for w in range(nF):
        lits = [E(w, x) for x in range(nF) if x != w]
        lo = dmin - off[w]; hi = D - off[w]
        cnf.extend(CardEnc.atleast(lits, bound=lo, vpool=pool, encoding=EncType.seqcounter).clauses)
        cnf.extend(CardEnc.atmost(lits, bound=hi, vpool=pool, encoding=EncType.seqcounter).clauses)
        gv = pool.id(('g', w)); g[w] = gv
        for cl in CardEnc.atleast(lits, bound=hi, vpool=pool, encoding=EncType.seqcounter).clauses:
            cnf.append(cl + [-gv])
        for cl in CardEnc.atmost(lits, bound=hi - 1, vpool=pool, encoding=EncType.seqcounter).clauses:
            cnf.append(cl + [gv])
    nD = 2 * e - n * dmin            # number of degree-D vertices (degrees dmin, D only)
    nDF = nD - r                      # in F u R (all root neighbours have degree D)
    cnf.extend(CardEnc.equals([g[w] for w in range(nF)], bound=nDF, vpool=pool, encoding=EncType.totalizer).clauses)
    eF = e - r - t - sum(len(B) for B in blocks)
    cnf.extend(CardEnc.equals([E(a, b) for a, b in allpairs], bound=eF, vpool=pool, encoding=EncType.totalizer).clauses)
    # every degree-D vertex has <= J degree-D neighbours
    yv = {}
    for w in range(nF):
        for x in range(nF):
            if x == w: continue
            v = pool.id(('y', w, x)); yv[(w, x)] = v
            cnf.append([-E(w, x), -g[x], v]); cnf.append([-v, E(w, x)]); cnf.append([-v, g[x]])
    for w in range(nF):
        ys = [yv[(w, x)] for x in range(nF) if x != w]
        bound = J - (1 if w in blk else 0)        # its root neighbour has degree D
        if bound < 0: cnf.append([-g[w]]); continue
        for cl in CardEnc.atmost(ys, bound=bound, vpool=pool, encoding=EncType.seqcounter).clauses:
            cnf.append(cl + [-g[w]])
    for i, (d, p) in enumerate(nb):
        c0 = 1 if p is not None else 0              # mate has degree D
        bound = J - c0
        lits = [g[w] for w in blocks[i]]
        if bound < len(lits):
            cnf.extend(CardEnc.atmost(lits, bound=bound, vpool=pool, encoding=EncType.seqcounter).clauses)
    # triangle deletion: d_a + d_b + d_c - 3 >= e - ex(n-3); pair deletion: d_a + d_b - [ab] >= e - ex(n-2)
    need3 = e - EX[n - 3]
    nd3 = need3 + 3 - 3 * dmin           # required total excess (number of degree-D vertices) of a triangle
    if t >= 1 and dmin + 2 * D - 3 < need3: cnf.append([])     # root triangle y, u, u' impossible
    def atleast_of(vs, k_):
        # clauses (to be OR-ed with a condition) saying at least k_ of the literals vs are true
        if k_ <= 0: return []
        if k_ > len(vs): return [[]]
        return [list(c) for c in itertools.combinations(vs, len(vs) - k_ + 1)]
    if nd3 >= 1:
        for a, b, c in itertools.combinations(range(nF), 3):
            for cl in atleast_of([g[a], g[b], g[c]], nd3):
                cnf.append([-E(a, b), -E(b, c), -E(a, c)] + cl)
        for i, B in enumerate(blocks):      # triangles u_i, w, w' (u_i has degree D)
            for w1, w2 in itertools.combinations(B, 2):
                for cl in atleast_of([g[w1], g[w2]], nd3 - 1):
                    cnf.append([-E(w1, w2)] + cl)
    need2 = e - EX[n - 2]
    if dmin + D - 1 < need2: cnf.append([])                    # edge y u_i impossible
    nd2a = need2 + 1 - 2 * dmin; nd2n = need2 - 2 * dmin
    for a, b in allpairs:
        for cl in atleast_of([g[a], g[b]], nd2a): cnf.append([-E(a, b)] + cl)
        for cl in atleast_of([g[a], g[b]], nd2n): cnf.append([E(a, b)] + cl)
    # counting bound for every F vertex x:
    #   sum_{z in N(x)} exc(z) - #{z in N(x) matched in N(x)} <= n - 1 - dmin * d_x
    mvar = {}
    for x in range(nF):
        terms = []; const = 0; nneg = 0
        for z in range(nF):
            if z == x: continue
            terms.append(yv[(x, z)])          # E(x,z) and deg z = D
            m = pool.id(('m', x, z)); mvar[(x, z)] = m
            cnf.append([-m, E(x, z)])
            if x in blk and z in blk and blk[x] == blk[z]:
                cnf.append([-E(x, z), m])     # common neighbour u_i
            else:
                ps = []
                for w in range(nF):
                    if w in (x, z): continue
                    pv = pool.id(('p', min(x, z), max(x, z), w))
                    cnf.append([-pv, E(x, w)]); cnf.append([-pv, E(z, w)])
                    ps.append(pv)
                cnf.append([-m] + ps)
            terms.append(-m); nneg += 1
        if x in blk:
            const += 1                        # u_i has degree D
            mu = pool.id(('mu', x))
            cnf.append([-mu] + [E(x, w) for w in blocks[blk[x]] if w != x])
            terms.append(-mu); nneg += 1
        for dx in (dmin, D):
            rhs = n - 1 - dmin * dx - const + nneg
            cond = [] if dx == dmin else [-g[x]]
            if rhs < 0: cnf.append(cond); continue
            if rhs >= len(terms): continue
            for cl in CardEnc.atmost(terms, bound=rhs, vpool=pool, encoding=EncType.seqcounter).clauses:
                cnf.append(cl + cond)
    for i, (d, p) in enumerate(nb):
        # u_i: neighbours y (degree dmin, matched iff p exists), mate (degree D, matched), B_i
        terms = []; nneg = 0
        const = (dmin - dmin) + ((D - dmin) if p is not None else 0)
        matched_const = 2 if p is not None else 0
        for x in blocks[i]:
            terms.append(g[x])
            mx = pool.id(('mb', i, x))
            cnf.append([-mx] + [E(x, w) for w in blocks[i] if w != x])
            terms.append(-mx); nneg += 1
        rhs = n - 1 - dmin * D - const + matched_const + nneg
        if rhs < 0: cnf.append([])
        elif rhs < len(terms):
            cnf.extend(CardEnc.atmost(terms, bound=rhs, vpool=pool, encoding=EncType.seqcounter).clauses)
    # optional root rule: every saturated degree-dmin vertex has at most t triangles
    if tmax and t < r // 2:
        for w in range(nF):
            # l(w,z): z is a degree-dmin neighbour of w
            ls = []
            for z in range(nF):
                if z == w: continue
                l = pool.id(('l', w, z)); ls.append(l)
                cnf.append([-E(w, z), g[z], l]); cnf.append([-l, E(w, z)]); cnf.append([-l, -g[z]])
            sat = pool.id(('sat', w))
            cnf.append([sat, g[w]] + ls)          # degree dmin and no degree-dmin neighbour -> sat
            ms = [mvar[(w, z)] for z in range(nF) if z != w]
            if w in blk: ms.append(pool.id(('mu', w)))
            # #matched neighbours = 2 t(w) <= 2 t  (m is only an upper indicator; need real lower bound)
            # use triangle indicators that are forced true by real triangles
            tl = []
            for z1 in range(nF):
                for z2 in range(z1 + 1, nF):
                    if w in (z1, z2): continue
                    tv = pool.id(('tri', w, z1, z2)); tl.append(tv)
                    cnf.append([-E(w, z1), -E(w, z2), -E(z1, z2), tv])
            if w in blk:
                for z in blocks[blk[w]]:
                    if z != w: tl.append(E(w, z))
            if t < len(tl):
                for cl in CardEnc.atmost(tl, bound=t, vpool=pool, encoding=EncType.seqcounter).clauses:
                    cnf.append(cl + [-sat])
    st = dict(nF=nF, blocks=blocks, Rv=Rv, nb=nb, g=g, dmin=dmin, D=D, J=J, nDF=nDF)
    return cnf, pool, E, st


def lex_clauses(perm, E, allpairs, pool, tag):
    cls = []; prev = None
    for (a, b) in allpairs:
        x = E(a, b); y = E(perm[a], perm[b])
        if x == y: continue
        cls.append(([-prev] if prev else []) + [x, -y])
        nxt = pool.id(('lex', tag, a, b))
        cls.append(([-prev] if prev else []) + [-x, -y, nxt])
        cls.append(([-prev] if prev else []) + [x, y, nxt])
        prev = nxt
    return cls


def count_vectors(st):
    nb = st['nb']; blocks = st['blocks']; Rv = st['Rv']; J = st['J']
    caps = [min(len(B), J - (1 if p is not None else 0)) for B, (d, p) in zip(blocks, nb)]
    rng = [range(0, c + 1) for c in caps] + [range(0, len(Rv) + 1)]
    out = []
    pidx = [i for i, (d, p) in enumerate(nb) if p is not None and p > i]
    sidx = [i for i, (d, p) in enumerate(nb) if p is None]
    for vec in itertools.product(*rng):
        if sum(vec) != st['nDF']: continue
        ok = all(vec[i] >= vec[i + 1] for i in pidx)
        ok = ok and all((vec[i], vec[i + 1]) >= (vec[k], vec[k + 1]) for i, k in zip(pidx, pidx[1:]))
        ok = ok and all(vec[i] >= vec[j] for i, j in zip(sidx, sidx[1:]))
        if ok: out.append(vec)
    return out


ST = {}

def cube_cls(vec):
    st = ST; E = st['E']; pool = IDPool(start_from=st['nv'] + 1)
    cls = []
    groups = st['blocks'] + [st['Rv']]
    nF = st['nF']
    allpairs = [(a, b) for a in range(nF) for b in range(a + 1, nF)]
    for gi, (grp, c) in enumerate(zip(groups, vec)):
        for idx, w in enumerate(grp):
            cls.append([st['g'][w]] if idx < c else [-st['g'][w]])
        for idx in range(len(grp) - 1):
            if (idx < c) == (idx + 1 < c):
                perm = list(range(nF)); a, b = grp[idx], grp[idx + 1]; perm[a] = b; perm[b] = a
                cls += lex_clauses(perm, E, allpairs, pool, (gi, idx))
    return cls


def solve(job):
    j, vec, base, timeout = job
    cls = cube_cls(vec)
    fn = f'{base}_s{j:05d}.cnf'
    nv = max([ST['nv']] + [abs(l) for c in cls for l in c])
    with open(base + '.cnf') as f:
        f.readline(); body = f.read()
    with open(fn, 'w') as f:
        f.write(f'p cnf {nv} {ST["nc"] + len(cls)}\n'); f.write(body)
        for c in cls: f.write(' '.join(map(str, c)) + ' 0\n')
    t0 = time.time()
    try:
        rr = subprocess.run([SOLV + '/kissat', '-q', fn], capture_output=True, text=True, timeout=timeout); code = rr.returncode
    except subprocess.TimeoutExpired:
        code = -1
    os.remove(fn)
    return {'cube': j, 'vec': list(vec), 'result': {10: 'SAT', 20: 'UNSAT'}.get(code, 'UNKNOWN'), 'time': round(time.time() - t0, 2)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int); ap.add_argument('e', type=int); ap.add_argument('t', type=int); ap.add_argument('out')
    ap.add_argument('--J', type=int, default=3); ap.add_argument('--tmax', action='store_true')
    ap.add_argument('--jobs', type=int, default=2); ap.add_argument('--timeout', type=int, default=3600)
    ap.add_argument('--ids', default=None); ap.add_argument('--list', action='store_true')
    ap.add_argument('--done', default=None); ap.add_argument('--log', default=None)
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    cnf, pool, E, st = build(a.n, a.e, a.t, a.J, a.tmax)
    base = os.path.join(a.out, f'S_n{a.n}e{a.e}_t{a.t}')
    cnf.to_file(base + '.cnf')
    st.update(E=E, nv=pool.top, nc=len(cnf.clauses))
    ST.update(st)
    vecs = count_vectors(st)
    jobs = list(enumerate(vecs))
    print('t', a.t, 'blocks', [len(B) for B in st['blocks']], 'R', len(st['Rv']), 'cubes', len(jobs), flush=True)
    if a.list:
        for j, v in jobs: print(j, v)
        return
    if a.ids: keep = set(map(int, a.ids.split(','))); jobs = [jb for jb in jobs if jb[0] in keep]
    if a.done and os.path.exists(a.done):
        fin = set(json.loads(l)['cube'] for l in open(a.done) if json.loads(l)['result'] == 'UNSAT')
        jobs = [jb for jb in jobs if jb[0] not in fin]
    log = open(a.log or base + '.jsonl', 'a')
    with ProcessPoolExecutor(a.jobs) as ex:
        futs = [ex.submit(solve, (j, v, base, a.timeout)) for j, v in jobs]
        for fu in as_completed(futs):
            r_ = fu.result(); r_['t'] = a.t
            log.write(json.dumps(r_) + '\n'); log.flush()
            print(r_, flush=True)


if __name__ == '__main__':
    main()
