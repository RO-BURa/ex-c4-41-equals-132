#!/usr/bin/env python3
"""CNF encoding: is there a C4-free graph with n vertices and exactly e edges
whose maximum-degree vertex (the root) has a given neighbourhood configuration?

Root = vertex 0, degree r = maximum degree.  Neighbours u_1..u_r with degrees d_i.
Edges among neighbours form a matching (two neighbours of the root cannot share a
second common neighbour).  The other neighbours of u_i (the block B_i) are distinct
for distinct i.  The remaining R vertices are at distance >= 3 from the root.
Free part F = (union of blocks) + R; only edges inside F are unknown.

Constraints used (all are necessary conditions, so UNSAT is a valid proof):
 * C4-free inside F, plus: two vertices of the same block have no common
   neighbour in F, no vertex of F has two neighbours in one block, no edge between
   blocks of matched neighbours;
 * every degree in [dmin, r], dmin = e - ex(n-1) (delete a vertex);
 * pair / triangle deletion bounds: removing 2 (3) vertices leaves <= ex(n-2) (ex(n-3));
 * total number of edges = e;
 * lex-leader symmetry breaking for symmetries of the configuration.
"""
import sys, json, itertools
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool, CNF
sys.path.insert(0, __import__('os').path.dirname(__file__))
from exvals import EX

def build(n, e, cfg, ex=EX, symbreak=True, kmax=True, excess=True, cap=True, tmin=True, unitsym=True, rmax=None, farcap=False):
    """cfg = dict(r, pairs=[(da,db),...], singles=[d,...])"""
    r = cfg['r']; pairs = cfg['pairs']; singles = cfg['singles']
    # rmax: largest degree allowed in F (default r).  rmax > r is used for the case where the root is
    # a vertex of degree r chosen among the degree-r vertices while some other vertices have degree
    # rmax (then the root rules below speak only about degree >= r vertices; see cubes4.py --rmax).
    if rmax is None: rmax = r
    dmin = e - ex[n-1]
    # neighbours list: (deg, partner index or None)
    nb = []
    for (a, b) in pairs:
        i = len(nb); nb.append([a, i+1]); nb.append([b, i])
    for d in singles:
        nb.append([d, None])
    assert len(nb) == r
    blocks = []  # list of lists of F-vertex ids
    fid = 0
    for (d, p) in nb:
        sz = d - 1 - (1 if p is not None else 0)
        blocks.append(list(range(fid, fid+sz))); fid += sz
    nF = n - 1 - r
    Rv = list(range(fid, nF))
    assert len(Rv) >= 0 and fid <= nF
    blk = {}
    for bi, B in enumerate(blocks):
        for w in B: blk[w] = bi
    M = len(pairs)
    eF = e - r - M - sum(len(B) for B in blocks)
    pool = IDPool()
    def E(a, b):
        if a > b: a, b = b, a
        return pool.id(('e', a, b))
    cnf = CNF()
    # order: create edge vars in lex order first
    allpairs = [(a, b) for a in range(nF) for b in range(a+1, nF)]
    for (a, b) in allpairs: E(a, b)
    forced0 = set()
    for (a, b) in allpairs:
        if a in blk and b in blk:
            ba, bb = blk[a], blk[b]
            if ba != bb and (nb[ba][1] == bb):
                forced0.add((a, b))
    for (a, b) in forced0:
        cnf.append([-E(a, b)])
    # same block pairs: no common neighbour in F; vertex: <=1 neighbour per block
    for x in range(nF):
        for B in blocks:
            Bx = [w for w in B if w != x]
            for w1, w2 in itertools.combinations(Bx, 2):
                cnf.append([-E(x, w1), -E(x, w2)])
    # C4-free inside F
    for a, b, c, d in itertools.combinations(range(nF), 4):
        for (p, q, s, t) in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
            # cycle p-q-s-t-p
            cnf.append([-E(p, q), -E(q, s), -E(s, t), -E(t, p)])
    # degrees
    off = {w: (1 if w in blk else 0) for w in range(nF)}
    ge = {}  # (w,k) -> literal for deg_G(w) >= k (k in dmin+1..dmin+2)
    for w in range(nF):
        lits = [E(w, x) for x in range(nF) if x != w]
        lo = dmin - off[w]; hi = rmax - off[w]
        enc = CardEnc.atleast(lits, bound=lo, vpool=pool, encoding=EncType.seqcounter) if lo > 0 else None
        if enc: cnf.extend(enc.clauses)
        if hi < 0:
            cnf.append([]); continue  # impossible degree window
        enc = CardEnc.atmost(lits, bound=hi, vpool=pool, encoding=EncType.seqcounter)
        cnf.extend(enc.clauses)
        # indicator literals deg >= dmin+1, dmin+2 : g -> (sum >= k)  and  (sum>=k) -> g
        for k in (dmin+1, dmin+2):
            kk = k - off[w]
            g = pool.id(('g', w, k))
            ge[(w, k)] = g
            if kk > len(lits):
                cnf.append([-g]); continue
            if kk <= 0:
                cnf.append([g]); continue
            # g -> sum>=kk : encode  sum(lits) + (kk)*(-g) >= kk  via: atleast on lits + kk copies of ~g? use reified via seqcounter
            # simple: (sum>=kk) -> g  : atmost(kk-1) over lits when ~g ; g -> atleast kk
            a1 = CardEnc.atleast(lits, bound=kk, vpool=pool, encoding=EncType.seqcounter)
            for cl in a1.clauses: cnf.append(cl + [-g])
            a2 = CardEnc.atmost(lits, bound=kk-1, vpool=pool, encoding=EncType.seqcounter)
            for cl in a2.clauses: cnf.append(cl + [g])
    def degexcess_clauses(verts_const, verts_var, need):
        """require sum of (deg - dmin) >= need over the set; verts_const: list of known degrees,
        verts_var: list of F vertices. returns list of 'extra literal' sets: each returned
        list is a disjunction of literals that must hold."""
        have = sum(d - dmin for d in verts_const)
        need = need - have
        if need <= 0: return []  # already satisfied: no clause needed
        if need == 1:
            return [[ge[(w, dmin+1)] for w in verts_var]]
        if need == 2:
            res = [[ge[(w, dmin+1)] for w in verts_var] ]
            # not exactly one with excess 1 and rest 0
            for w in verts_var:
                res.append([ge[(w, dmin+2)]] + [ge[(x, dmin+1)] for x in verts_var if x != w])
            return res
        return None  # unsupported -> caller decides
    # pair deletion: d_a + d_b - [ab] >= e - ex(n-2)
    need2 = e - ex[n-2]
    # triangle deletion: d_a+d_b+d_c - 3 >= e - ex(n-3)
    need3 = e - ex[n-3]
    info = {'dmin': dmin, 'nF': nF, 'R': len(Rv), 'eF': eF, 'blocks': [len(B) for B in blocks]}
    # pairs inside F
    for a, b in allpairs:
        for adj in (0, 1):
            nd = need2 + adj - 2*dmin
            if nd <= 0: continue
            cls = degexcess_clauses([], [a, b], nd)
            if cls is None: continue
            for cl in cls:
                cnf.append(cl + ([-E(a, b)] if adj else [E(a, b)]))
    # triangles inside F
    nd3 = need3 + 3 - 3*dmin
    if nd3 > 0:
        for a, b, c in itertools.combinations(range(nF), 3):
            cls = degexcess_clauses([], [a, b, c], nd3)
            if cls is None: break
            tri = [-E(a, b), -E(b, c), -E(a, c)]
            for cl in cls: cnf.append(cl + tri)
        # triangles u_i, w, w' (w,w' in B_i)
        for bi, B in enumerate(blocks):
            for w1, w2 in itertools.combinations(B, 2):
                cls = degexcess_clauses([nb[bi][0]], [w1, w2], nd3)
                if cls is None: continue
                for cl in cls: cnf.append(cl + [-E(w1, w2)])
    # total edges in F
    enc = CardEnc.equals([E(a, b) for (a, b) in allpairs], bound=eF, vpool=pool, encoding=EncType.totalizer)
    cnf.extend(enc.clauses)
    # implied: total degree excess  sum_w (d_w - dmin) = 2e - n*dmin  (exact when r <= dmin+2)
    if excess and r - dmin <= 2 and r > dmin:
        fixed = (r - dmin) + sum(d - dmin for d, _ in nb)
        lits = [ge[(w, k)] for w in range(nF) for k in range(dmin+1, rmax+1)]
        tot = 2*e - n*dmin - fixed
        if tot < 0 or tot > len(lits): cnf.append([])
        else:
            enc = CardEnc.equals(lits, bound=tot, vpool=pool, encoding=EncType.totalizer)
            cnf.extend(enc.clauses)
    # root choice: among vertices of maximum degree r, the root has the most neighbours of
    # degree r (k of them).  Hence every degree-r vertex has <= k neighbours of degree r.
    # degree exactly r (needed only when rmax > r; otherwise ge(x, r) already means degree r)
    def DR(x):
        if rmax == r: return ge[(x, r)]
        v = pool.id(('dr', x))
        if ('dr', x) not in _dr_done:
            _dr_done.add(('dr', x))
            cnf.append([-v, ge[(x, r)]]); cnf.append([-v, -ge[(x, r+1)]]); cnf.append([v, -ge[(x, r)], ge[(x, r+1)]])
        return v
    _dr_done = set()
    if kmax and r > dmin and r - dmin <= 2:
        k = sum(1 for d, _ in nb if d == r)
        info['kmax'] = k
        for w in range(nF):
            ys = []
            for x in range(nF):
                if x == w: continue
                y = pool.id(('y', w, x))
                cnf.append([-E(w, x), -DR(x), y])
                ys.append(y)
            c0 = 0
            if w in blk and nb[blk[w]][0] == r: c0 = 1
            bound = k - c0
            if bound < 0:
                cnf.append([-DR(w)]); continue
            if bound < len(ys):
                a = CardEnc.atmost(ys, bound=bound, vpool=pool, encoding=EncType.seqcounter)
                for cl in a.clauses: cnf.append(cl + [-DR(w)])
        for i, (d, p) in enumerate(nb):
            if d != r: continue
            c0 = 1 + (1 if p is not None and nb[p][0] == r else 0)
            lits = [DR(x) for x in blocks[i]]
            bound = k - c0
            if bound < 0: cnf.append([]); continue
            if bound < len(lits):
                cnf.extend(CardEnc.atmost(lits, bound=bound, vpool=pool, encoding=EncType.seqcounter).clauses)
    # capacity (counting) constraint for every vertex x: the second neighbourhoods of the
    # neighbours of x are disjoint, so  sum_{y in N(x)} (d_y - 1) - 2 t(x) <= n - 1 - d_x,
    # t(x) = #triangles at x = #edges inside N(x) (a matching).  With exc(v) = d_v - dmin:
    #   sum_{y in N(x)} exc(y) - #{y in N(x): y matched inside N(x)} <= n - 1 - dmin*d_x.
    _far_done = set()
    if cap and r - dmin <= 2 and r > dmin:
        def excl(y):   # literals whose sum is exc(y) for F vertex y
            return [ge[(y, k)] for k in range(dmin+1, rmax+1)]
        for x in range(nF):
            terms = []    # literals counted positively
            const = 0     # constant part of the left side
            nneg = 0      # number of "not matched" literals added (offset)
            for y in range(nF):
                if y == x: continue
                for gl in excl(y):
                    a = pool.id(('ca', x, y, gl))
                    cnf.append([-E(x, y), -gl, a]); terms.append(a)
                m = pool.id(('m', x, y))
                cnf.append([-m, E(x, y)])
                ps = []
                for z in range(nF):
                    if z in (x, y): continue
                    p = pool.id(('p', min(x, y), max(x, y), z))
                    cnf.append([-p, E(x, z)]); cnf.append([-p, E(y, z)])
                    ps.append(p)
                if x in blk and y in blk and blk[x] == blk[y]:
                    pass  # common neighbour u_i counts: x,y same block both adjacent to u_i
                mlits = ps[:]
                if x in blk and y in blk and blk[x] == blk[y]:
                    mlits = None  # y is matched in N(x) iff E(x,y) (common neighbour u_i)
                if mlits is None:
                    cnf.append([-E(x, y), m])  # allow m when edge present
                else:
                    cnf.append([-m] + mlits)
                terms.append(-m); nneg += 1
            if x in blk:  # neighbour u_i
                bi = blk[x]
                const += nb[bi][0] - dmin
                mu = pool.id(('mu', x))   # u_i matched in N(x): x has a mate in its own block
                cnf.append([-mu] + [E(x, w) for w in blocks[bi] if w != x])
                terms.append(-mu); nneg += 1
            if farcap:
                # every vertex other than x is a neighbour, a second neighbour, or "far" (distance
                # >= 3), so  |N2(x)| + #far(x) = n - 1 - d_x: the far vertices use up capacity too.
                # far indicator f is forced true when w is not within distance 2 of x.
                for w in range(nF):
                    if w == x: continue
                    if x in blk and w in blk and blk[x] == blk[w]: continue   # common neighbour u_i
                    f = pool.id(('far', min(x, w), max(x, w)))
                    terms.append(f)
                    if (min(x, w), max(x, w)) in _far_done: continue
                    _far_done.add((min(x, w), max(x, w)))
                    cnf.append([f, E(x, w)] + [pool.id(('p', min(x, w), max(x, w), z)) for z in range(nF) if z not in (x, w)])
                for j_, Bj in enumerate(blocks):
                    if x in blk and (blk[x] == j_ or nb[j_][1] == blk[x]): continue   # neighbour / via mate
                    f = pool.id(('faru', x, j_))
                    terms.append(f)
                    cnf.append([f] + [E(x, w) for w in Bj])
                if x not in blk:
                    const += 1   # x in R: the root is at distance 3
            for j in range(0, rmax - dmin + 1):
                rhs = n - 1 - dmin*(dmin + j) - const + nneg
                cond = [] if j == 0 else [-ge[(x, dmin + j)]]
                if rhs < 0:
                    cnf.append(cond); continue
                if rhs >= len(terms): continue
                for cl in CardEnc.atmost(terms, bound=rhs, vpool=pool, encoding=EncType.seqcounter).clauses:
                    cnf.append(cl + cond)
        # the same for each root neighbour u_i (degree d_i known)
        for i, (d, p) in enumerate(nb):
            terms = []; nneg = 0
            const = (r - dmin) + (nb[p][0] - dmin if p is not None else 0)
            matched_const = (2 if p is not None else 0)  # root and partner are matched in N(u_i)
            for x in blocks[i]:
                for gl in excl(x): terms.append(gl)
                mx = pool.id(('mb', i, x))
                cnf.append([-mx] + [E(x, w) for w in blocks[i] if w != x])
                terms.append(-mx); nneg += 1
            if farcap:
                for w in range(nF):
                    if w in blk and (blk[w] == i or (p is not None and blk[w] == p)): continue
                    terms.append(pool.id(('faru', w, i)))   # same indicator as above (w far from u_i)
                    if w not in blk:
                        cnf.append([pool.id(('faru', w, i))] + [E(w, b) for b in blocks[i]])
            rhs = n - 1 - dmin*d - const + matched_const + nneg
            if rhs < 0: cnf.append([])
            elif rhs < len(terms):
                cnf.extend(CardEnc.atmost(terms, bound=rhs, vpool=pool, encoding=EncType.seqcounter).clauses)
    # second tie-break for the root: among degree-r vertices with the most (k) degree-r
    # neighbours, the root has the fewest triangles (M = matching size in N(root)).
    # Hence every degree-r vertex with k degree-r neighbours lies in >= M triangles,
    # i.e. has >= 2M neighbours matched inside its neighbourhood.
    if tmin and kmax and cap and r > dmin and r - dmin <= 2:
        k = sum(1 for d, _ in nb if d == r)
        for x in range(nF):
            c0 = 1 if (x in blk and nb[blk[x]][0] == r) else 0
            ys = [pool.id(('y', x, y)) for y in range(nF) if y != x]
            K = pool.id(('K', x))
            need = k - c0
            if need <= 0:
                cnf.append([K])
            elif need <= len(ys):
                # (sum ys >= need) -> K   ==   ~K -> sum ys <= need-1
                for cl in CardEnc.atmost(ys, bound=need-1, vpool=pool, encoding=EncType.seqcounter).clauses:
                    cnf.append(cl + [K])
            else:
                cnf.append([-K])
            ms = [pool.id(('m', x, y)) for y in range(nF) if y != x]
            if x in blk: ms.append(pool.id(('mu', x)))
            if 2*M > len(ms):
                cnf.append([-DR(x), -K]); continue
            if M > 0:
                for cl in CardEnc.atleast(ms, bound=2*M, vpool=pool, encoding=EncType.seqcounter).clauses:
                    cnf.append(cl + [-DR(x), -K])
        for i, (d, p) in enumerate(nb):
            if d != r: continue
            c0 = 1 + (1 if p is not None and nb[p][0] == r else 0)
            # k_r(u_i) = c0 + #deg-r vertices in B_i ; t(u_i) = [p] + #edges inside B_i
            lits = [DR(x) for x in blocks[i]]
            need = k - c0
            K = pool.id(('Ku', i))
            if need <= 0: cnf.append([K])
            elif need <= len(lits):
                for cl in CardEnc.atmost(lits, bound=need-1, vpool=pool, encoding=EncType.seqcounter).clauses:
                    cnf.append(cl + [K])
            else: cnf.append([-K])
            tneed = M - (1 if p is not None else 0)
            if tneed > 0:
                ins = [E(a, b) for a, b in itertools.combinations(blocks[i], 2)]
                if tneed > len(blocks[i]) // 2: cnf.append([-K]); continue
                for cl in CardEnc.atleast(ins, bound=tneed, vpool=pool, encoding=EncType.seqcounter).clauses:
                    cnf.append(cl + [-K])
    # ---- symmetry breaking (lex-leader, X >=lex sigma(X), fixed order allpairs)
    perms = []
    def vperm(mapping):
        p = list(range(nF))
        for a, b in mapping.items(): p[a] = b
        return p
    for B in blocks + [Rv]:
        for w1, w2 in zip(B, B[1:]):
            perms.append(vperm({w1: w2, w2: w1}))
    # neighbour-unit swaps
    def unit_swap(i, j):  # swap blocks i and j elementwise (same size)
        m = {}
        for a, b in zip(blocks[i], blocks[j]): m[a] = b; m[b] = a
        return m
    singles_idx = [i for i in range(r) if nb[i][1] is None]
    if not unitsym: singles_idx = []
    for i, j in zip(singles_idx, singles_idx[1:]):
        if nb[i][0] == nb[j][0]: perms.append(vperm(unit_swap(i, j)))
    pair_idx = [i for i in range(r) if nb[i][1] is not None and nb[i][1] > i]
    if not unitsym: pair_idx = []
    for i in pair_idx:
        j = i + 1
        if nb[i][0] == nb[j][0]: perms.append(vperm(unit_swap(i, j)))
    for i, k in zip(pair_idx, pair_idx[1:]):
        if (nb[i][0], nb[i+1][0]) == (nb[k][0], nb[k+1][0]):
            m = unit_swap(i, k); m.update(unit_swap(i+1, k+1)); perms.append(vperm(m))
    for p in (perms if symbreak else []):
        prev = None
        for (a, b) in allpairs:
            x = E(a, b); y = E(p[a], p[b])
            if x == y: continue
            # under prev: x >= y
            cnf.append(([-prev] if prev else []) + [x, -y])
            nxt = pool.id(('lex', id(p), a, b))
            cnf.append(([-prev] if prev else []) + [-x, -y, nxt])
            cnf.append(([-prev] if prev else []) + [x, y, nxt])
            prev = nxt
    info['mvar'] = {k_[1:]: v_ for k_, v_ in pool.obj2id.items() if isinstance(k_, tuple) and k_ and k_[0] in ('m', 'mu')
                    and (k_[0] == 'mu' or len(k_) == 3)} if False else _mvars(pool)
    info['nperms'] = len(perms)
    info['nvars'] = pool.top; info['nclauses'] = len(cnf.clauses)
    info['ge'] = ge
    return cnf, info, (lambda a, b: E(a, b)), nb, blocks, Rv

def _mvars(pool):
    out = {}
    for k_, v_ in pool.obj2id.items():
        if isinstance(k_, tuple) and len(k_) >= 2 and k_[0] in ('m', 'mu', 'p'):
            out[k_] = v_
    return out

def configs(n, e, ex=EX, kmax=True, rmax=None):
    dmin = e - ex[n-1]
    rmin = -(-2*e // n)
    out = []
    for r in range(max(rmin, dmin), n):
        if 1 + r + r*(dmin-1) - 2*(r//2) > n: break
        # max neighbour degree: other neighbours at dmin, all matched
        slack = n - (1 + r + r*(dmin-1) - 2*(r//2))
        degs = range(dmin, min(r, dmin + slack) + 1)
        for M in range(0, r//2 + 1):
            for prs in itertools.combinations_with_replacement(
                    [(a, b) for a in degs for b in degs if a >= b], M):
                if 1 + r + sum(a+b-2 for a,b in prs) + (r-2*M)*(dmin-1) - 2*M > n: continue
                for sg in itertools.combinations_with_replacement(degs, r - 2*M):
                    sg = tuple(sorted(sg, reverse=True))
                    nbdeg = [x for p in prs for x in p] + list(sg)
                    Bsum = sum(d-1 for d in nbdeg) - 2*M
                    R = n - 1 - r - Bsum
                    if R < 0: continue
                    nF = n - 1 - r
                    rest = 2*e - r - sum(nbdeg)
                    if not (nF*dmin <= rest <= nF*(rmax if rmax else r)): continue
                    eF = e - r - M - Bsum
                    if eF < 0 or eF > nF*(nF-1)//2: continue
                    if nF < len(ex) and eF > ex[nF]: continue
                    # matched-pair triangle with root: r + da + db - 3 >= e - ex(n-3)
                    if any(r + a + b - 3 < e - ex[n-3] for (a, b) in prs): continue
                    # two degree values {dmin, r}: e_hh - e_ll = (r*n_h - dmin*n_l)/2 ; if > 0 the
                    # root (chosen to have the most degree-r neighbours) has k >= 1
                    if kmax and r == dmin + 1:
                        nh = 2*e - n*dmin; nl = n - nh
                        k = sum(1 for d in nbdeg if d == r)
                        if r*nh - dmin*nl > 0 and k == 0: continue
                    out.append({'r': r, 'pairs': list(prs), 'singles': list(sg)})
    return out

if __name__ == '__main__':
    n, e = int(sys.argv[1]), int(sys.argv[2])
    cs = configs(n, e)
    print(len(cs), 'configs')
    for c in cs: print(json.dumps(c))
