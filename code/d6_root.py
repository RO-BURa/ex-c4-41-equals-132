#!/usr/bin/env python3
"""Root = a vertex y of minimum degree dmin with the FEWEST neighbours of degree dmin (a of them).

Setting: n, e with dmin = e - ex(n-1), every degree in {dmin, D = dmin+1}, and every degree-D vertex has at
most J neighbours of degree D.  Then every degree-dmin vertex has >= a degree-dmin neighbours.
With n_D = 2e - n dmin degree-D vertices: e_DD - e_mm = (D n_D - dmin n_m)/2 and e_DD <= J n_D / 2, so the
sum over degree-dmin vertices of their degree-dmin neighbours, 2 e_mm, is bounded and a <= amax.

N(y) = u_1..u_dmin (a of degree dmin, dmin-a of degree D), spanning a matching (pairs) of t edges.
F = blocks B_i (|B_i| = d_i - 1 - [u_i matched]), R = vertices at distance >= 3 from y.
Constraints: as in s_root.py (C4-freeness, degree window, counts, the counting bound for every vertex,
pair/triangle deletion bounds, the J bound), plus the root rule "every degree-dmin vertex has >= a
degree-dmin neighbours" and (--tmax) "a degree-dmin vertex with exactly a degree-dmin neighbours has at most
t triangles" (root = such vertex with the most triangles).
Cubes: number of degree-D vertices in every block and in R; degrees sorted inside a group; same-degree
swaps broken by lex-leader on the edge variables; interchangeable root neighbours ordered by counts.
"""
import sys, os, json, time, itertools, argparse, subprocess
from concurrent.futures import ProcessPoolExecutor, as_completed
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enc import EX

SOLV = os.path.expanduser('~/tools')
GLOB = False
TMIN = False
FARMAX = False
UNITLEX = False
JEX = False


def configs(n, e, J):
    dmin = e - EX[n - 1]; D = dmin + 1
    nD = 2 * e - n * dmin; nm = n - nD
    assert 0 <= nD <= n
    # e_DD - e_mm = (D nD - dmin nm) / 2, e_DD <= J nD / 2  ->  2 e_mm <= J nD - (D nD - dmin nm)
    amax = (J * nD - (D * nD - dmin * nm)) // nm if nm else 0
    out = []
    for a in range(0, min(amax, dmin) + 1):
        for p_DD in range(0, (dmin - a) // 2 + 1):
            for p_Dm in range(0, min(dmin - a - 2 * p_DD, a) + 1):
                for p_mm in range(0, (a - p_Dm) // 2 + 1):
                    sD = dmin - a - 2 * p_DD - p_Dm; sm = a - p_Dm - 2 * p_mm
                    pairs = [(D, D)] * p_DD + [(D, dmin)] * p_Dm + [(dmin, dmin)] * p_mm
                    singles = [D] * sD + [dmin] * sm
                    t = len(pairs)
                    nbdeg = [x for p in pairs for x in p] + singles
                    Bsum = sum(d - 1 for d in nbdeg) - 2 * t
                    R = n - 1 - dmin - Bsum
                    if R < 0: continue
                    out.append({'a': a, 'pairs': pairs, 'singles': singles})
    return out, amax


def atleast_of(vs, k_):
    if k_ <= 0: return []
    if k_ > len(vs): return [[]]
    return [list(c) for c in itertools.combinations(vs, len(vs) - k_ + 1)]


def build(n, e, cfg, J, tmax):
    dmin = e - EX[n - 1]; D = dmin + 1; r = dmin
    a = cfg['a']; pairs = cfg['pairs']; singles = cfg['singles']
    nb = []
    for (x, z) in pairs:
        i = len(nb); nb.append((x, i + 1)); nb.append((z, i))
    for d in singles: nb.append((d, None))
    assert len(nb) == r and sum(1 for d, _ in nb if d == dmin) == a
    t = len(pairs)
    blocks = []; fid = 0
    for d, p in nb:
        sz = d - 1 - (1 if p is not None else 0)
        blocks.append(list(range(fid, fid + sz))); fid += sz
    nF = n - 1 - r
    Rv = list(range(fid, nF))
    blk = {w: i for i, B in enumerate(blocks) for w in B}
    exu = [d - dmin for d, _ in nb]          # excess of root neighbours
    pool = IDPool()
    def E(x, z):
        if x > z: x, z = z, x
        return pool.id(('e', x, z))
    allpairs = [(x, z) for x in range(nF) for z in range(x + 1, nF)]
    for x, z in allpairs: E(x, z)
    cnf = CNF()
    for x, z in allpairs:
        if x in blk and z in blk and nb[blk[x]][1] == blk[z]:
            cnf.append([-E(x, z)])                       # u_i ~ u_j: no B_i - B_j edge
    for x in range(nF):
        for B in blocks:
            Bx = [w for w in B if w != x]
            for w1, w2 in itertools.combinations(Bx, 2):
                cnf.append([-E(x, w1), -E(x, w2)])       # <= 1 neighbour per block
    for p_, q_, s_, u_ in itertools.combinations(range(nF), 4):
        for (w1, w2, w3, w4) in ((p_, q_, s_, u_), (p_, q_, u_, s_), (p_, s_, q_, u_)):
            cnf.append([-E(w1, w2), -E(w2, w3), -E(w3, w4), -E(w4, w1)])
    off = {w: (1 if w in blk else 0) for w in range(nF)}
    g = {}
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
    nD = 2 * e - n * dmin
    nDF = nD - sum(exu)
    cnf.extend(CardEnc.equals([g[w] for w in range(nF)], bound=nDF, vpool=pool, encoding=EncType.totalizer).clauses)
    eF = e - r - t - sum(len(B) for B in blocks)
    cnf.extend(CardEnc.equals([E(x, z) for x, z in allpairs], bound=eF, vpool=pool, encoding=EncType.totalizer).clauses)
    # y(w,x): x is a degree-D neighbour;  l(w,x): x is a degree-dmin neighbour (both exact)
    yv = {}; lv = {}
    for w in range(nF):
        for x in range(nF):
            if x == w: continue
            v = pool.id(('y', w, x)); yv[(w, x)] = v
            cnf.append([-E(w, x), -g[x], v]); cnf.append([-v, E(w, x)]); cnf.append([-v, g[x]])
            l = pool.id(('l', w, x)); lv[(w, x)] = l
            cnf.append([-E(w, x), g[x], l]); cnf.append([-l, E(w, x)]); cnf.append([-l, -g[x]])
    # J bound
    for w in range(nF):
        ys = [yv[(w, x)] for x in range(nF) if x != w]
        bound = J - (exu[blk[w]] if w in blk else 0)
        if bound < 0: cnf.append([-g[w]]); continue
        if bound < len(ys):
            for cl in CardEnc.atmost(ys, bound=bound, vpool=pool, encoding=EncType.seqcounter).clauses:
                cnf.append(cl + [-g[w]])
    for i, (d, p) in enumerate(nb):
        if d != D: continue
        bound = J - (exu[p] if p is not None else 0)
        lits = [g[w] for w in blocks[i]]
        if bound < 0: cnf.append([])
        elif bound < len(lits):
            cnf.extend(CardEnc.atmost(lits, bound=bound, vpool=pool, encoding=EncType.seqcounter).clauses)
    # deletion bounds
    need3 = e - EX[n - 3]; nd3 = need3 + 3 - 3 * dmin
    need2 = e - EX[n - 2]; nd2a = need2 + 1 - 2 * dmin; nd2n = need2 - 2 * dmin
    for (x, z) in pairs:
        if (x - dmin) + (z - dmin) < nd3: cnf.append([])          # triangle y u u'
    for d, p in nb:
        if (d - dmin) < nd2a: cnf.append([])                      # edge y u_i
        if p is not None and exu[nb.index((d, p))] + (nb[p][0] - dmin) < nd2a: cnf.append([])
    if nd3 >= 1:
        for x, z, w in itertools.combinations(range(nF), 3):
            for cl in atleast_of([g[x], g[z], g[w]], nd3):
                cnf.append([-E(x, z), -E(z, w), -E(x, w)] + cl)
        for i, B in enumerate(blocks):
            for w1, w2 in itertools.combinations(B, 2):
                for cl in atleast_of([g[w1], g[w2]], nd3 - exu[i]):
                    cnf.append([-E(w1, w2)] + cl)
    for x, z in allpairs:
        for cl in atleast_of([g[x], g[z]], nd2a): cnf.append([-E(x, z)] + cl)
        for cl in atleast_of([g[x], g[z]], nd2n): cnf.append([E(x, z)] + cl)
    for i, B in enumerate(blocks):       # edges u_i w
        for w in B:
            for cl in atleast_of([g[w]], nd2a - exu[i]): cnf.append(cl)
    # counting bound, F vertices
    mvar = {}
    for x in range(nF):
        terms = []; const = 0; nneg = 0
        for z in range(nF):
            if z == x: continue
            terms.append(yv[(x, z)])
            m = pool.id(('m', x, z)); mvar[(x, z)] = m
            cnf.append([-m, E(x, z)])
            if x in blk and z in blk and blk[x] == blk[z]:
                cnf.append([-E(x, z), m])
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
            const += exu[blk[x]]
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
    # counting bound, root neighbours
    for i, (d, p) in enumerate(nb):
        terms = []; nneg = 0
        const = exu[p] if p is not None else 0
        matched_const = 2 if p is not None else 0
        for x in blocks[i]:
            terms.append(g[x])
            mx = pool.id(('mb', i, x))
            cnf.append([-mx] + [E(x, w) for w in blocks[i] if w != x])
            terms.append(-mx); nneg += 1
        rhs = n - 1 - dmin * d - const + matched_const + nneg
        if rhs < 0: cnf.append([])
        elif rhs < len(terms):
            cnf.extend(CardEnc.atmost(terms, bound=rhs, vpool=pool, encoding=EncType.seqcounter).clauses)
    # counting bound for the root itself
    if sum(exu) - 2 * t > n - 1 - dmin * dmin: cnf.append([])
    # root rule: every degree-dmin vertex has >= a degree-dmin neighbours
    tie = {}
    for w in range(nF):
        ls = [lv[(w, x)] for x in range(nF) if x != w]
        c = 1 if (w in blk and nb[blk[w]][0] == dmin) else 0
        for cl in CardEnc.atleast(ls, bound=a - c, vpool=pool, encoding=EncType.seqcounter).clauses if a - c > 0 else []:
            cnf.append(cl + [g[w]])
        if tmax or TMIN:
            tv_ = pool.id(('tie', w)); tie[w] = tv_
            # forced when degree dmin with <= a degree-dmin neighbours
            if a + 1 - c <= 0: continue          # never a tie
            if a + 1 - c > len(ls): cnf.append([tv_, g[w]])
            else:
                for cl in CardEnc.atleast(ls, bound=a + 1 - c, vpool=pool, encoding=EncType.seqcounter).clauses:
                    cnf.append(cl + [tv_, g[w]])
    for i, (d, p) in enumerate(nb):
        if d != dmin: continue
        c = 1 + (1 if (p is not None and nb[p][0] == dmin) else 0)   # y and maybe the mate
        need = a - c
        if need > 0:
            cnf.extend(atleast_of([-g[w] for w in blocks[i]], need))
    if tmax and t < r // 2:
        for w in range(nF):
            if w not in tie: continue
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
                    cnf.append(cl + [-tie[w]])
    if GLOB:
        # global identity for degrees in {dmin, D}:  e_DD - e_mm = (D n_D - dmin n_m) / 2
        lits = []; c_dd = 0; c_mm = 0
        for x, z in allpairs:
            dd = pool.id(('dd', x, z)); mm = pool.id(('mm', x, z))
            cnf.append([-dd, E(x, z)]); cnf.append([-dd, g[x]]); cnf.append([-dd, g[z]])
            cnf.append([dd, -E(x, z), -g[x], -g[z]])
            cnf.append([-mm, E(x, z)]); cnf.append([-mm, -g[x]]); cnf.append([-mm, -g[z]])
            cnf.append([mm, -E(x, z), g[x], g[z]])
            lits += [dd, -mm]
        for i, B in enumerate(blocks):
            for w in B:
                if exu[i] == 1: lits.append(g[w])          # u_i w is a D-D edge iff w has degree D
                else: lits.append(g[w])                    # u_i w is an m-m edge iff w has degree dmin: -(-g)
        nmm_blk = sum(len(B) for i, B in enumerate(blocks) if exu[i] == 0)
        for i, (d, p) in enumerate(nb):
            if d == dmin: c_mm += 1                        # y u_i
            if p is not None and p > i:
                if d == D and nb[p][0] == D: c_dd += 1
                if d == dmin and nb[p][0] == dmin: c_mm += 1
        nD_ = 2 * e - n * dmin; nm_ = n - nD_
        target2 = D * nD_ - dmin * nm_
        assert target2 % 2 == 0
        # sum dd + #(-mm true) + [block terms] = e_DD_F + (#mm vars - e_mm_F) + (blockDD + (nmm_blk - blockmm))
        # e_DD - e_mm = target2/2  ->  total = target2/2 - c_dd + c_mm + (#mm vars) + nmm_blk
        bound = target2 // 2 - c_dd + c_mm + len(allpairs) + nmm_blk
        if 0 <= bound <= len(lits):
            cnf.extend(CardEnc.equals(lits, bound=bound, vpool=pool, encoding=EncType.totalizer).clauses)
        else:
            cnf.append([])
    if TMIN and t > 0:
        # root rule variant: among degree-dmin vertices with exactly a degree-dmin neighbours the root has the
        # FEWEST triangles, so every such vertex has >= t triangles (real triangle indicators)
        for w in range(nF):
            if w not in tie: continue
            tl = []
            for z1 in range(nF):
                for z2 in range(z1 + 1, nF):
                    if w in (z1, z2): continue
                    tv = pool.id(('trr', w, z1, z2)); tl.append(tv)
                    cnf.append([-tv, E(w, z1)]); cnf.append([-tv, E(w, z2)]); cnf.append([-tv, E(z1, z2)])
            if w in blk:
                for z in blocks[blk[w]]:
                    if z != w: tl.append(E(w, z))
            for cl in CardEnc.atleast(tl, bound=t, vpool=pool, encoding=EncType.seqcounter).clauses:
                cnf.append(cl + [-tie[w]])
    farlists = {}
    if FARMAX:
        # third root rule (with --tmax): among ties with the most triangles (t), the root has the most
        # degree-D vertices at distance >= 3.  Condition literal ct[w] is forced true when w is a tie with
        # >= t real triangles; far indicators are forced true for real far vertices (upper bound, sound).
        assert tmax
        for w in range(nF):
            if w not in tie: continue
            tl = []
            for z1 in range(nF):
                for z2 in range(z1 + 1, nF):
                    if w in (z1, z2): continue
                    tv = pool.id(('tre', w, z1, z2)); tl.append(tv)
                    cnf.append([-tv, E(w, z1)]); cnf.append([-tv, E(w, z2)]); cnf.append([-tv, E(z1, z2)])
                    cnf.append([tv, -E(w, z1), -E(w, z2), -E(z1, z2)])
            if w in blk:
                for z in blocks[blk[w]]:
                    if z != w: tl.append(E(w, z))
            ct = pool.id(('ct', w))
            if t == 0: cnf.append([ct, -tie[w]])
            elif t <= len(tl):
                for cl in CardEnc.atmost(tl, bound=t - 1, vpool=pool, encoding=EncType.seqcounter).clauses:
                    cnf.append(cl + [ct, -tie[w]])
            fl = []
            for x in range(nF):
                if x == w or (w in blk and x in blk and blk[w] == blk[x]): continue
                f = pool.id(('fr', w, x))
                ps = [pool.id(('p', min(w, x), max(w, x), z)) for z in range(nF) if z not in (w, x)]
                cnf.append([f, E(w, x)] + ps)
                fd = pool.id(('frd', w, x))
                cnf.append([fd, -f, -g[x]])          # far and degree D -> fd
                fl.append(fd)
            for j_, Bj in enumerate(blocks):
                if nb[j_][0] != D: continue
                if w in blk and (blk[w] == j_ or nb[j_][1] == blk[w]): continue
                f = pool.id(('fru', w, j_))
                cnf.append([f] + [E(w, z) for z in Bj])
                fl.append(f)
            farlists[w] = (ct, fl)
    st = dict(nF=nF, blocks=blocks, Rv=Rv, nb=nb, g=g, dmin=dmin, D=D, J=J, nDF=nDF, exu=exu, farlists=farlists)
    return cnf, pool, E, st


def lex_clauses(perm, E, allpairs, pool, tag):
    cls = []; prev = None
    for (x, z) in allpairs:
        v1 = E(x, z); v2 = E(perm[x], perm[z])
        if v1 == v2: continue
        cls.append(([-prev] if prev else []) + [v1, -v2])
        nxt = pool.id(('lex', tag, x, z))
        cls.append(([-prev] if prev else []) + [-v1, -v2, nxt])
        cls.append(([-prev] if prev else []) + [v1, v2, nxt])
        prev = nxt
    return cls


def count_vectors(st):
    nb = st['nb']; blocks = st['blocks']; Rv = st['Rv']; J = st['J']; D = st['D']; exu = st['exu']
    caps = []
    for B, (d, p) in zip(blocks, nb):
        caps.append(min(len(B), J - (exu[p] if p is not None else 0)) if d == D else len(B))
    rng = [range(0, max(c, -1) + 1) for c in caps] + [range(0, len(Rv) + 1)]
    pidx = [i for i, (d, p) in enumerate(nb) if p is not None and p > i]
    sidx = [i for i, (d, p) in enumerate(nb) if p is None]
    out = []
    for vec in itertools.product(*rng):
        if sum(vec) != st['nDF']: continue
        ok = True
        for i in pidx:          # swap inside a pair of equal degrees
            if nb[i][0] == nb[i + 1][0] and vec[i] < vec[i + 1]: ok = False
        for i, k in zip(pidx, pidx[1:]):
            if (nb[i][0], nb[i + 1][0]) == (nb[k][0], nb[k + 1][0]) and (vec[i], vec[i + 1]) < (vec[k], vec[k + 1]): ok = False
        for i, j in zip(sidx, sidx[1:]):
            if nb[i][0] == nb[j][0] and vec[i] < vec[j]: ok = False
        if ok: out.append(vec)
    return out


ST = {}

def cube_cls(vec):
    st = ST; E = st['E']; pool = IDPool(start_from=st['nv'] + 1)
    cls = []; nF = st['nF']
    allpairs = [(x, z) for x in range(nF) for z in range(x + 1, nF)]
    for w, (ct, fl) in st.get('farlists', {}).items():
        cR = vec[-1]
        if cR < len(fl):
            for cl in CardEnc.atmost(fl, bound=cR, vpool=pool, encoding=EncType.seqcounter).clauses:
                cls.append(cl + [-ct])
    if UNITLEX:
        # unit swaps that fix the cube: blocks with equal counts of interchangeable root neighbours
        nb = st['nb']; blocks = st['blocks']
        def swp(pairs_):
            perm = list(range(nF))
            for i_, j_ in pairs_:
                for x, z in zip(blocks[i_], blocks[j_]): perm[x] = z; perm[z] = x
            return perm
        gens = []
        for i, (d, p) in enumerate(nb):
            if p is not None and p > i and nb[p][0] == d and vec[i] == vec[p]: gens.append(swp([(i, p)]))
        pidx = [i for i, (d, p) in enumerate(nb) if p is not None and p > i]
        for i, k in zip(pidx, pidx[1:]):
            if (nb[i][0], nb[i + 1][0]) == (nb[k][0], nb[k + 1][0]) and (vec[i], vec[i + 1]) == (vec[k], vec[k + 1]):
                gens.append(swp([(i, k), (i + 1, k + 1)]))
        sidx = [i for i, (d, p) in enumerate(nb) if p is None]
        for i, j in zip(sidx, sidx[1:]):
            if nb[i][0] == nb[j][0] and vec[i] == vec[j]: gens.append(swp([(i, j)]))
        for gi_, perm in enumerate(gens):
            cls += lex_clauses(perm, E, allpairs, pool, ('u', gi_))
    if JEX:
        # some degree-D vertex has exactly J (= 4) degree-D neighbours (graphs with all <= J-1 are done by --J J-1)
        nb = st['nb']; blocks = st['blocks']; J = st['J']; g = st['g']; D = st['D']; exu = st['exu']
        trivially = any(d == D and (exu[p] if p is not None else 0) + vec[i] >= J for i, (d, p) in enumerate(nb))
        if not trivially:
            blk = {w: i for i, B in enumerate(blocks) for w in B}
            ors = []
            for w in range(nF):
                c0 = 1 if (w in blk and nb[blk[w]][0] == D) else 0
                ys = [pool.id(('yj', w, x)) for x in range(nF) if x != w]
                for x in range(nF):
                    if x == w: continue
                    yv = pool.id(('yj', w, x)); cls.append([-yv, E(w, x)]); cls.append([-yv, g[x]])
                ex_ = pool.id(('jex', w)); ors.append(ex_)
                cls.append([-ex_, g[w]])
                if J - c0 > len(ys): cls.append([-ex_]); continue
                for cl in CardEnc.atleast(ys, bound=J - c0, vpool=pool, encoding=EncType.seqcounter).clauses:
                    cls.append(cl + [-ex_])
            cls.append(ors)
    for gi, (grp, c) in enumerate(zip(st['blocks'] + [st['Rv']], vec)):
        for idx, w in enumerate(grp):
            cls.append([st['g'][w]] if idx < c else [-st['g'][w]])
        for idx in range(len(grp) - 1):
            if (idx < c) == (idx + 1 < c):
                perm = list(range(nF)); x, z = grp[idx], grp[idx + 1]; perm[x] = z; perm[z] = x
                cls += lex_clauses(perm, E, allpairs, pool, (gi, idx))
    return cls


def solve(job):
    j, vec, base, timeout, proof = job
    cls = cube_cls(vec)
    fn = f'{base}_s{j:05d}.cnf'
    nv = max([ST['nv']] + [abs(l) for c in cls for l in c])
    with open(base + '.cnf') as f:
        f.readline(); body = f.read()
    with open(fn, 'w') as f:
        f.write(f'p cnf {nv} {ST["nc"] + len(cls)}\n'); f.write(body)
        for c in cls: f.write(' '.join(map(str, c)) + ' 0\n')
    cmd = [SOLV + '/kissat', '-q', fn]
    if proof: cmd = [SOLV + '/kissat', '-q', '--no-binary', fn, fn[:-4] + '.drat']
    t0 = time.time()
    try:
        rr = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout); code = rr.returncode
    except subprocess.TimeoutExpired:
        code = -1
    if not proof: os.remove(fn)
    return {'cube': j, 'vec': list(vec), 'result': {10: 'SAT', 20: 'UNSAT'}.get(code, 'UNKNOWN'), 'time': round(time.time() - t0, 2)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int); ap.add_argument('e', type=int); ap.add_argument('cfg', type=int); ap.add_argument('out')
    ap.add_argument('--J', type=int, default=3); ap.add_argument('--tmax', action='store_true')
    ap.add_argument('--jobs', type=int, default=2); ap.add_argument('--timeout', type=int, default=3600)
    ap.add_argument('--ids', default=None); ap.add_argument('--list', action='store_true')
    ap.add_argument('--done', default=None); ap.add_argument('--log', default=None)
    ap.add_argument('--proof', action='store_true'); ap.add_argument('--glob', action='store_true'); ap.add_argument('--tmin', action='store_true'); ap.add_argument('--farmax', action='store_true'); ap.add_argument('--unitlex', action='store_true'); ap.add_argument('--jex', action='store_true')
    a = ap.parse_args()
    global GLOB, TMIN, FARMAX, UNITLEX, JEX
    GLOB = a.glob; TMIN = a.tmin; FARMAX = a.farmax; UNITLEX = a.unitlex; JEX = a.jex
    if TMIN: assert not a.tmax
    cfgs, amax = configs(a.n, a.e, a.J)
    if a.cfg < 0:
        print('amax', amax)
        for i, c in enumerate(cfgs): print(i, c)
        return
    cfg = cfgs[a.cfg]
    os.makedirs(a.out, exist_ok=True)
    cnf, pool, E, st = build(a.n, a.e, cfg, a.J, a.tmax)
    base = os.path.join(a.out, f'D6_n{a.n}e{a.e}_J{a.J}_c{a.cfg:02d}')
    cnf.to_file(base + '.cnf')
    st.update(E=E, nv=pool.top, nc=len(cnf.clauses))
    ST.update(st)
    vecs = count_vectors(st)
    jobs = list(enumerate(vecs))
    print('cfg', a.cfg, cfg, 'blocks', [len(B) for B in st['blocks']], 'R', len(st['Rv']), 'cubes', len(jobs), flush=True)
    if a.list:
        for j, v in jobs: print(j, v)
        return
    if a.ids: keep = set(map(int, a.ids.split(','))); jobs = [jb for jb in jobs if jb[0] in keep]
    if a.done and os.path.exists(a.done):
        fin = set((json.loads(l)['cfg'], json.loads(l)['cube']) for l in open(a.done) if json.loads(l)['result'] == 'UNSAT')
        jobs = [jb for jb in jobs if (a.cfg, jb[0]) not in fin]
    log = open(a.log or base + '.jsonl', 'a')
    with ProcessPoolExecutor(a.jobs) as ex:
        futs = [ex.submit(solve, (j, v, base, a.timeout, a.proof)) for j, v in jobs]
        for fu in as_completed(futs):
            r_ = fu.result(); r_['cfg'] = a.cfg; r_['J'] = a.J; r_['tmax'] = a.tmax; r_['tmin'] = a.tmin; r_['farmax'] = a.farmax; r_['unitlex'] = a.unitlex; r_['jex'] = a.jex
            log.write(json.dumps(r_) + '\n'); log.flush()
            print(r_, flush=True)


if __name__ == '__main__':
    main()
