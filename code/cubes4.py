#!/usr/bin/env python3
"""Cube-and-conquer, version 4.  Same count-vector cubes as cubes2.py/cubes3.py (same cube numbers
for r = dmin+1), but inside a cube the degrees are fixed vertex by vertex: in every block (and in R)
the vertices are put in nonincreasing order of degree.  This is a choice of labelling (within-block
permutations are symmetries), so it loses no graph.  The remaining symmetries are broken by
lex-leader clauses (same variable order as enc.build) for
  * swaps of two consecutive vertices of the same block (or of R) with the same fixed degree,
  * swaps of two interchangeable root neighbours (with their blocks) whose blocks have the same
    degree pattern.
Every such permutation maps the cube formula (without symmetry-breaking clauses) to itself, so the
lex-least member of each orbit satisfies all added clauses: UNSAT of all cubes is a proof.
For r = dmin+2 each count-vector entry (total excess of a block) is further split into the sorted
excess pattern of the block; cube id = 1000*vector index + pattern index.
usage: cubes4.py n e cfg outdir [--jobs 4] [--timeout s] [--proof] [--only ...] [--log f] [--done f]"""
import sys, os, json, time, subprocess, argparse, itertools
from concurrent.futures import ProcessPoolExecutor, as_completed
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enc import build, configs
from cubes2 import count_vectors
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

SOLV = os.path.expanduser('~/tools')

def lex_clauses(perm_map, nF, E, pool, tag):
    allpairs = [(a, b) for a in range(nF) for b in range(a+1, nF)]
    p = list(range(nF))
    for a, b in perm_map.items(): p[a] = b
    cls = []; prev = None
    for (a, b) in allpairs:
        x = E(a, b); y = E(p[a], p[b])
        if x == y: continue
        cls.append(([-prev] if prev else []) + [x, -y])
        nxt = pool.id(('lx4', tag, a, b))
        cls.append(([-prev] if prev else []) + [-x, -y, nxt])
        cls.append(([-prev] if prev else []) + [x, y, nxt])
        prev = nxt
    return cls

def patterns(total, size, maxe):
    """nonincreasing tuples of length size, entries in 0..maxe, summing to total"""
    out = []
    def rec(i, rem, cap, cur):
        if i == size:
            if rem == 0: out.append(tuple(cur))
            return
        for v in range(min(cap, rem), -1, -1):
            if v * (size - i) < rem: break
            rec(i+1, rem - v, v, cur + [v])
    rec(0, total, maxe, [])
    return out

USE_P77 = False
RMAX = None   # largest degree in F when it exceeds the root degree (Delta = 8 with a degree-7 root)
TIGHT = False # the counting bound L2 is an equality for a vertex of the largest degree (n = 41: yes)
MV = {}
EXIST0 = False  # case M': some tied candidate has no saturated neighbour (with --satmax, c_root >= 1)
NEAR7S0 = False  # k = 3, sat5, c_root = 0, root far vertex degree dmin: every tied candidate without saturated neighbour has all degree-r vertices within distance 2
S0FAR7 = False   # same cubes, complementary case: some tied candidate without saturated neighbour has a degree-r vertex at distance >= 3
AMAX = None
NOSAT = False  # case N0: no degree-dmin vertex has all its neighbours of larger degree
NEAR7 = False  # case Z6 test: tied candidates have every degree-r vertex within distance 2
C5 = 0         # experiment (k = 3): rule = fewest degree-dmin neighbours with >= C5 degree-r neighbours
MINJ = False   # experiment (k = 3): rule 5 = fewest (sum over degree-dmin neighbours y of their degree-r neighbour counts)
MCASE = False  # case M (k = 3, root with no saturated neighbour): some tied candidate has one
SATMAX = False # k = 3: rule 5 = MOST saturated degree-dmin neighbours, rule 6 = fewest degree-r far vertices
SAT5 = False  # k = 3: rule 5 = fewest saturated degree-dmin neighbours (instead of the far rule)
SAT6 = False  # sixth root rule for k = 4 (fewest saturated degree-dmin neighbours): tied candidates have >= as many saturated degree-dmin neighbours as the root
FAR6 = False  # fifth root rule: fewest degree-r vertices at distance >= 3 (used for k = 3, |R| = 1)
TYPEA = None  # 'A' or 'NA': fourth root rule (configuration order), see p77_clauses
NR6 = False   # case A: no degree-dmin vertex has all neighbours of degree dmin+1 and only one triangle
FARCAP = False # add the far-vertex terms to the capacity constraints (enc.build farcap)
MRANGE = None # allowed numbers of degree-RMAX vertices (as a pair lo, hi)

def minj_clauses(pats, nb, blocks, Rv, E, dmin, r, nF, pool, hi, blk, k, P, H):
    """rule 5 (experiment): fewest J, J(x) = sum over the degree-dmin neighbours y of x of the number of
    degree-r neighbours of y.  Tied candidates (degree r, k degree-r neighbours, p77 = P) have J >= J_root."""
    from pysat.card import CardEnc, EncType
    groups = blocks + [Rv]
    lo = [w for g, pat in zip(groups, pats) for w, ex in zip(g, pat) if ex == 0]
    def jconst_u(i):   # j of root neighbour u_i of degree dmin
        d, p = nb[i]
        return 1 + (1 if (p is not None and nb[p][0] == r) else 0) + sum(1 for ex in pats[i] if ex == 1)
    Jroot = sum(jconst_u(i) for i, (d, p) in enumerate(nb) if d == dmin)
    cls = []
    for x in H:
        # tie literal: Kx and (p77 >= 1 if P >= 1)
        Kx = pool.id(('K77', x))
        tie = [-Kx]
        if P >= 1:
            qj = pool.id(('qj', x)); tie.append(-qj)
            for y in H:
                for z_ in H:
                    if x != y and x != z_ and y < z_:
                        a, b, c = sorted((x, y, z_)); cls.append([-E(a, b), -E(a, c), -E(b, c), qj])
            if x in blk and nb[blk[x]][0] == r:
                for w in blocks[blk[x]]:
                    if w != x and w in hi: cls.append([-E(x, w), qj])
        const = 0; terms = []
        # degree-dmin neighbours of x: F vertices y in lo, and u_i if x in B_i with u_i of degree dmin
        if x in blk and nb[blk[x]][0] == dmin:
            const += jconst_u(blk[x])
        nlo = 0
        for y in lo:
            if y == x: continue
            # y contributes 1 (x itself) + #(degree-r neighbours w != x of y)
            ey = E(x, y)
            a1 = pool.id(('jx', x, y)); terms.append(a1); cls.append([-a1, ey])
            for w in H:
                if w in (x, y): continue
                a2 = pool.id(('jp', x, y, w)); terms.append(a2)
                cls.append([-a2, ey]); cls.append([-a2, E(y, w)])
            if y in blk and nb[blk[y]][0] == r:
                a3 = pool.id(('jpu', x, y)); terms.append(a3); cls.append([-a3, ey])
        need = Jroot - const
        if need > len(terms): cls.append(tie)
        elif need > 0:
            for cl in CardEnc.atleast(terms, bound=need, vpool=pool, encoding=EncType.seqcounter).clauses:
                cls.append(cl + tie)
    return cls

def c5_clauses(pats, nb, blocks, Rv, E, dmin, r, nF, pool, hi, blk, k, P, H, th):
    """experiment: tied candidates have at least as many degree-dmin neighbours with >= th degree-r
    neighbours as the root."""
    from pysat.card import CardEnc, EncType
    groups = blocks + [Rv]
    lo = [w for g, pat in zip(groups, pats) for w, ex in zip(g, pat) if ex == 0]
    def ju(i):
        d, p = nb[i]
        return 1 + (1 if (p is not None and nb[p][0] == r) else 0) + sum(1 for ex in pats[i] if ex == 1)
    croot = sum(1 for i, (d, p) in enumerate(nb) if d == dmin and ju(i) >= th)
    cls = []
    if croot == 0: return cls
    hv = {}
    for y in lo:
        # h(y) -> y has >= th degree-r neighbours
        h = pool.id(('h5', y)); hv[y] = h
        nbs = [E(y, w) for w in H]
        c0 = 1 if (y in blk and nb[blk[y]][0] == r) else 0
        need = th - c0
        if need > len(nbs): cls.append([-h])
        elif need > 0:
            for cl in CardEnc.atleast(nbs, bound=need, vpool=pool, encoding=EncType.seqcounter).clauses:
                cls.append(cl + [-h])
    for x in H:
        Kx = pool.id(('K77', x)); tie = [-Kx]
        if P >= 1:
            qj = pool.id(('qc5', x)); tie.append(-qj)
            for y in H:
                for z_ in H:
                    if x != y and x != z_ and y < z_:
                        a, b, c = sorted((x, y, z_)); cls.append([-E(a, b), -E(a, c), -E(b, c), qj])
            if x in blk and nb[blk[x]][0] == r:
                for w in blocks[blk[x]]:
                    if w != x and w in hi: cls.append([-E(x, w), qj])
        terms = []
        for y in lo:
            if y == x: continue
            a_ = pool.id(('c5t', x, y)); terms.append(a_)
            cls.append([-a_, E(x, y)]); cls.append([-a_, hv[y]])
        const = 1 if (x in blk and nb[blk[x]][0] == dmin and ju(blk[x]) >= th) else 0
        need = croot - const
        if need > len(terms): cls.append(tie)
        elif need > 0:
            for cl in CardEnc.atleast(terms, bound=need, vpool=pool, encoding=EncType.seqcounter).clauses:
                cls.append(cl + tie)
    return cls

def p77_clauses(pats, nb, blocks, Rv, E, dmin, r, nF, pool):
    """Third tie-break for the root (r = dmin+1): among the degree-r vertices with the most (k)
    degree-r neighbours and, among those, the fewest triangles, the root has the most triangles
    whose three vertices all have degree r.  So every degree-r vertex with k degree-r neighbours
    lies in at most P such triangles, P = number of matched pairs of degree-r vertices in N(root)
    Used only when the root has M = floor(r/2) triangles: then every candidate also has exactly
    floor(r/2) triangles (the second rule gives >= M), so the third rule applies to all of them.
    Degrees are fixed in the cube, so this is a plain cardinality condition."""
    from pysat.card import CardEnc, EncType
    k = sum(1 for d, _ in nb if d == r)
    P = sum(1 for i, (d, p) in enumerate(nb) if p is not None and p > i and d == r and nb[p][0] == r)
    M = sum(1 for i, (d, p) in enumerate(nb) if p is not None and p > i)
    if M != r // 2:
        return []   # only then does the second rule (fewest triangles) leave every candidate tied
    groups = blocks + [Rv]
    hi = set()
    for g, pat in zip(groups, pats):
        for w, ex in zip(g, pat):
            if ex == 1: hi.add(w)
    blk = {}
    for bi, B in enumerate(blocks):
        for w in B: blk[w] = bi
    cls = []
    tri = {}
    def T(x, y, z):
        key = tuple(sorted((x, y, z)))
        if key not in tri:
            t = pool.id(('t77',) + key); tri[key] = t
            a, b, c = key
            cls.append([-E(a, b), -E(a, c), -E(b, c), t])
        return tri[key]
    H = sorted(hi)
    # SAT5: for k = 3 the saturated-neighbour rule is the fifth rule (the far rule is then not used)
    mex = []   # case M: literals "this tied candidate has a saturated neighbour"
    use6 = SAT6 and (k == 4 or (k == 3 and FAR6 and len(Rv) == 1) or (k == 3 and (SAT5 or SATMAX)))
    z6 = (k == 3 and len(Rv) == 1 and Rv[0] not in hi and os.environ.get('Z6') is not None)   # root's far vertex has degree dmin (off by default: slower in tests)
    if use6:
        lo6 = set()
        for g, pat in zip(groups, pats):
            for w, ex in zip(g, pat):
                if ex == 0: lo6.add(w)
        svars = {}
        def sv(y):
            # saturated: y (degree dmin) has no neighbour of degree dmin; forced only one way (sv -> saturated)
            if y not in svars:
                v_ = pool.id(('sv', y)); svars[y] = v_
                for w in lo6:
                    if w != y: cls.append([-v_, -E(y, w)])
                if y in blk and nb[blk[y]][0] == dmin: cls.append([-v_])
                elif SATMAX or S0FAR7:   # also saturated -> sv (needed for upper bounds)
                    cls.append([v_] + [E(y, w) for w in lo6 if w != y])
            return svars[y]
        satu = {}
        c_root = 0
        for i, (d, p) in enumerate(nb):
            if d != dmin: continue
            ok = all(ex_ == 1 for ex_ in pats[i]) and (p is None or nb[p][0] == r)
            v_ = pool.id(('satu', i)); satu[i] = v_
            cls.append([v_] if ok else [-v_])
            c_root += ok
    for x in H:
        c0 = 1 if (x in blk and nb[blk[x]][0] == r) else 0
        nbl = [E(x, y) for y in H if y != x]
        tl = [T(x, y, z) for y in H for z in H if x != y and x != z and y < z]
        if c0:   # x, u_i, w (w in the same block, degree r) is an all-r triangle iff x ~ w
            tl += [E(x, w) for w in blocks[blk[x]] if w != x and w in hi]
        need = k - c0
        if need > len(nbl): continue
        Kx = pool.id(('K77', x))
        if need <= 0:
            cls.append([Kx])
        else:
            for cl in CardEnc.atmost(nbl, bound=need - 1, vpool=pool, encoding=EncType.seqcounter).clauses:
                cls.append(cl + [Kx])
        if P < len(tl):
            for cl in CardEnc.atmost(tl, bound=P, vpool=pool, encoding=EncType.seqcounter).clauses:
                cls.append(cl + [-Kx])
        if FAR6 and k == 3 and len(Rv) == 1 and Rv[0] in hi:
            # fifth root rule (see FAR6): a candidate with p77 = P (same type as the root) has its one
            # far vertex of degree r, so every degree-dmin vertex is within distance 2 of x.
            # (P >= 1: p77 <= P is enforced above, so "p77 >= 1" means p77 = P; P = 0: every candidate.)
            q = pool.id(('q77', x))
            lecond = [-pool.id(('le6', x))] if SAT5 else ([-pool.id(('ge6', x))] if SATMAX else [])   # far rule = rule 6: only sat-ties
            if P >= 1:
                for t_ in tl: cls.append([-t_, q])
            else:
                cls.append([q])
            def pv2(a_, b_, z_): return MV[('p', min(a_, b_), max(a_, b_), z_)]
            for w in range(nF):
                if w == x or w in hi: continue
                if x in blk and w in blk and blk[x] == blk[w]: continue
                cls.append([-Kx, -q] + lecond + [E(x, w)] + [pv2(x, w, z) for z in range(nF) if z not in (x, w)])
            for j_, Bj in enumerate(blocks):     # root neighbours of degree dmin
                if nb[j_][0] != dmin: continue
                if x in blk and (blk[x] == j_ or nb[j_][1] == blk[x]): continue
                cls.append([-Kx, -q] + lecond + [E(x, w) for w in Bj])
        if TYPEA:
            # type rule (see TYPEA): every degree-r neighbour of x is matched in N(x) (A) / some is not (NA)
            def pv(a_, b_, z_): return MV[('p', min(a_, b_), max(a_, b_), z_)]
            nbr7 = [y for y in H if y != x]
            if TYPEA in ('A', 'A1'):
                cnd = [-Kx]
                if TYPEA == 'A1':      # only candidates with p77 >= 1
                    qa = pool.id(('qa', x)); cnd = [-Kx, -qa]
                    for t_ in tl: cls.append([-t_, qa])
                for y in nbr7:
                    if x in blk and y in blk and blk[x] == blk[y]: continue
                    cls.append(cnd + [-E(x, y)] + [pv(x, y, z) for z in range(nF) if z not in (x, y)])
                if c0:
                    cls.append(cnd + [E(x, w) for w in blocks[blk[x]] if w != x])
            else:
                ums = []
                for y in nbr7:
                    if x in blk and y in blk and blk[x] == blk[y]: continue
                    um = pool.id(('um', x, y)); ums.append(um)
                    cls.append([-um, E(x, y)])
                    for z in range(nF):
                        if z in (x, y): continue
                        cls.append([-um, -E(x, z), -E(y, z)])
                if c0:
                    um = pool.id(('umu', x)); ums.append(um)
                    for w in blocks[blk[x]]:
                        if w != x: cls.append([-um, -E(x, w)])
                cls.append([-Kx] + ums)
        if use6:
            # sixth root rule (see SAT6): a tied candidate has >= c_root saturated degree-dmin neighbours
            if k == 4:
                tie = [-Kx] + ([-pool.id(('qa', x))] if TYPEA == 'A1' else [])
                if TYPEA == 'A1':
                    for t_ in tl: cls.append([-t_, pool.id(('qa', x))])
            else:   # k = 3 with the fifth rule active: ties are candidates with p77 = P
                if SAT5 or SATMAX:
                    qs = pool.id(('q77s', x))
                    if P >= 1:
                        for t_ in tl: cls.append([-t_, qs])
                    else:
                        cls.append([qs])
                    tie = [-Kx, -qs]
                elif not z6:
                    tie = [-Kx] + ([-pool.id(('q77', x))] if P >= 1 else [])
                else:
                    # root's far vertex has degree dmin: tied candidates also have their far vertex of
                    # degree dmin, i.e. every degree-r vertex within distance 2.  nf is forced true then.
                    qq = pool.id(('q77b', x))
                    if P >= 1:
                        for t_ in tl: cls.append([-t_, qq])
                    else:
                        cls.append([qq])
                    nf = pool.id(('nf7', x)); fws = []
                    for w in H:
                        if w == x or (x in blk and w in blk and blk[x] == blk[w]): continue
                        fw = pool.id(('fw', x, w)); fws.append(fw)
                        cls.append([-fw, -E(x, w)])
                        for z_ in range(nF):
                            if z_ not in (x, w): cls.append([-fw, -E(x, z_), -E(w, z_)])
                    for j_, Bj in enumerate(blocks):     # root neighbours of degree r
                        if nb[j_][0] != r: continue
                        if x in blk and (blk[x] == j_ or nb[j_][1] == blk[x]): continue
                        fw = pool.id(('fwu', x, j_)); fws.append(fw)
                        for w in Bj: cls.append([-fw, -E(x, w)])
                    cls.append([nf] + fws)
                    tie = [-Kx, -qq, -nf]
            cnt = []
            for y in sorted(lo6):
                if y == x: continue
                a_ = pool.id(('s6', x, y)); cnt.append(a_)
                cls.append([-a_, E(x, y)]); cls.append([-a_, sv(y)])
                if (SATMAX or S0FAR7) and k == 3: cls.append([a_, -E(x, y), -sv(y)])
            if x in blk and nb[blk[x]][0] == dmin:
                cnt.append(satu[blk[x]])      # u_i itself (constant 0/1 as a literal)
            if EXIST0 and k == 3:
                exv = pool.id(('e0x', x)); mex.append(exv)
                for t_ in tie: cls.append([-exv, -t_])       # exv -> x is a tied candidate
                for c_ in cnt: cls.append([-exv, -c_])       # exv -> x has no saturated neighbour
            if MCASE and k == 3:
                exv = pool.id(('mex', x)); mex.append(exv)
                for t_ in tie: cls.append([-exv, -t_])       # exv -> x is a tied candidate
                cls.append([-exv] + cnt)                      # exv -> x has a saturated neighbour
            if SATMAX and k == 3:
                # rule 5 = most saturated neighbours: a tied candidate has at most c_root of them
                if c_root < len(cnt):
                    for cl in CardEnc.atmost(cnt, bound=c_root, vpool=pool, encoding=EncType.seqcounter).clauses:
                        cls.append(cl + tie)
                g6 = pool.id(('ge6', x))   # forced true when x has >= c_root saturated neighbours (a sat-tie)
                if c_root == 0: cls.append([g6])
                else:
                    for cl in CardEnc.atmost(cnt, bound=c_root - 1, vpool=pool, encoding=EncType.seqcounter).clauses:
                        cls.append(cl + [g6])
            elif c_root > len(cnt): cls.append(tie)
            elif c_root > 0:
                for cl in CardEnc.atleast(cnt, bound=c_root, vpool=pool, encoding=EncType.seqcounter).clauses:
                    cls.append(cl + tie)
            if SAT5 and FAR6:
                le = pool.id(('le6', x))    # forced true when x has at most c_root saturated neighbours
                if c_root + 1 > len(cnt): cls.append([le])
                else:
                    for cl in CardEnc.atleast(cnt, bound=c_root + 1, vpool=pool, encoding=EncType.seqcounter).clauses:
                        cls.append(cl + [le])
    for i, (d, p) in enumerate(nb):
        if d != r: continue
        mate7 = p is not None and nb[p][0] == r
        hb = [w for w in blocks[i] if w in hi]
        if 1 + mate7 + len(hb) != k: continue
        if TYPEA in ('A', 'A1'):
            ines_ = [E(a, b) for a, b in itertools.combinations(hb, 2)]
            conds = [[]] if (TYPEA == 'A' or mate7) else [[-e_] for e_ in ines_]
            for cd in conds:
                if p is None: cls.append(list(cd)); continue
                for w in hb:
                    cls.append(cd + [E(w, w2) for w2 in blocks[i] if w2 != w])
            if p is None and TYPEA == 'A': continue
        elif TYPEA == 'NA' and p is not None:
            ums = []
            for w in hb:
                um = pool.id(('umb', i, w)); ums.append(um)
                for w2 in blocks[i]:
                    if w2 != w: cls.append([-um, -E(w, w2)])
            cls.append(ums)
        if FAR6 and k == 3 and len(Rv) == 1 and Rv[0] in hi:
            # root neighbour u_i as a candidate with p77 = P: every degree-dmin vertex within distance 2
            ines = [E(a, b) for a, b in itertools.combinations(hb, 2)]
            uncond = mate7 or P == 0              # P = 0: no condition (all candidates have p77 = 0)
            lec = []
            if SATMAX:   # far rule is rule 6: only for u_i with exactly c_root saturated neighbours
                cntu = [sv(w) for w in blocks[i] if w in lo6]
                cadd = 1 if (p is not None and nb[p][0] == dmin and all(ex_ == 1 for ex_ in pats[p])) else 0
                geu = pool.id(('ge6u', i)); lec = [-geu]
                nb_ = c_root - cadd - 1          # geu forced unless count <= c_root - 1
                if nb_ < 0: cls.append([geu])
                elif nb_ < len(cntu):
                    for cl in CardEnc.atmost(cntu, bound=nb_, vpool=pool, encoding=EncType.seqcounter).clauses:
                        cls.append(cl + [geu])
            if SAT5:   # far rule is rule 6: only for u_i with exactly c_root saturated neighbours
                cntu = [sv(w) for w in blocks[i] if w in lo6]
                cadd = 1 if (p is not None and nb[p][0] == dmin and all(ex_ == 1 for ex_ in pats[p])) else 0
                leu = pool.id(('le6u', i)); lec = [-leu]
                nb_ = c_root - cadd + 1
                if nb_ > len(cntu): cls.append([leu])
                elif nb_ > 0:
                    for cl in CardEnc.atleast(cntu, bound=nb_, vpool=pool, encoding=EncType.seqcounter).clauses:
                        cls.append(cl + [leu])
                # nb_ <= 0: u_i has more than c_root saturated neighbours, so leu stays free (no tie)
            for w in range(nF):
                if w in hi: continue
                if w in blk and (blk[w] == i or (p is not None and blk[w] == p)): continue
                near = [E(w, b) for b in blocks[i]]
                if uncond:
                    cls.append(lec + near)
                else:
                    for e_ in ines: cls.append(lec + [-e_] + near)
        if use6 and (c_root > 0 or ((SATMAX or MCASE) and k == 3)):
            ines6 = [E(a, b) for a, b in itertools.combinations(hb, 2)]
            if k == 4:
                conds6 = [[]] if (TYPEA != 'A1' or mate7) else [[-e_] for e_ in ines6]
            else:
                conds6 = [[]] if (mate7 or P == 0) else [[-e_] for e_ in ines6]
                if z6:
                    # u_i tied only if every degree-r vertex is within distance 2 of u_i
                    nfu = pool.id(('nf7u', i)); fws = []
                    for w in H:
                        if w in blk and (blk[w] == i or (p is not None and blk[w] == p)): continue
                        fw = pool.id(('fwb', i, w)); fws.append(fw)
                        for b_ in blocks[i]: cls.append([-fw, -E(w, b_)])
                    cls.append([nfu] + fws)
                    conds6 = [cd + [-nfu] for cd in conds6]
            cnt = [sv(w) for w in blocks[i] if w in lo6]
            if p is not None and nb[p][0] == dmin:
                ok = all(ex_ == 1 for ex_ in pats[p])    # mate: neighbours root, u_i (degree r) and B_p
                c_add = 1 if ok else 0
            else:
                c_add = 0
            need6 = c_root - c_add
            if EXIST0 and k == 3 and not c_add:
                for ci_, cd in enumerate(conds6):
                    exv = pool.id(('e0u', i, ci_)); mex.append(exv)
                    for l_ in cd: cls.append([-exv, -l_])      # exv -> u_i is tied
                    for c_ in cnt: cls.append([-exv, -c_])     # exv -> u_i has no saturated neighbour
            if MCASE and k == 3:
                for ci_, cd in enumerate(conds6):
                    exv = pool.id(('mexu', i, ci_)); mex.append(exv)
                    for l_ in cd: cls.append([-exv, -l_])      # exv -> u_i is tied (cd literals false)
                    cls.append([-exv] + cnt + ([pool.id(('one',))] if c_add else []))
                    if c_add: cls.append([pool.id(('one',))])
            if SATMAX and k == 3:
                for cd in conds6:
                    if need6 < 0: cls.append(list(cd))
                    elif need6 < len(cnt):
                        for cl in CardEnc.atmost(cnt, bound=need6, vpool=pool, encoding=EncType.seqcounter).clauses:
                            cls.append(cd + cl)
                conds6 = []
            for cd in conds6:
                if need6 > len(cnt): cls.append(list(cd))
                elif need6 > 0:
                    for cl in CardEnc.atleast(cnt, bound=need6, vpool=pool, encoding=EncType.seqcounter).clauses:
                        cls.append(cd + cl)
        ins = [E(a, b) for a, b in itertools.combinations(hb, 2)]
        bound = P - (1 if mate7 else 0)
        if bound < 0: cls.append([]); continue
        if bound < len(ins):
            cls += CardEnc.atmost(ins, bound=bound, vpool=pool, encoding=EncType.seqcounter).clauses
    if EXIST0 and k == 3:
        assert SATMAX and c_root >= 1, "case M' needs --satmax and a root with a saturated neighbour"
        cls.append(mex)
    if MCASE and k == 3:
        assert c_root == 0, 'case M is only for cubes whose root has no saturated neighbour'
        cls.append(mex)
    if MINJ and k == 3:
        cls += minj_clauses(pats, nb, blocks, Rv, E, dmin, r, nF, pool, hi, blk, k, P, H)
    if NEAR7 and k == 3:
        def pv3(a_, b_, z_): return MV[('p', min(a_, b_), max(a_, b_), z_)]
        for x in H:
            Kx = pool.id(('K77', x)); tie = [-Kx]
            if P >= 1:
                qn = pool.id(('qn7', x)); tie.append(-qn)
                for y in H:
                    for z_ in H:
                        if x != y and x != z_ and y < z_:
                            a, b, c = sorted((x, y, z_)); cls.append([-E(a, b), -E(a, c), -E(b, c), qn])
                if x in blk and nb[blk[x]][0] == r:
                    for w in blocks[blk[x]]:
                        if w != x and w in hi: cls.append([-E(x, w), qn])
            for w in H:
                if w == x or (x in blk and w in blk and blk[x] == blk[w]): continue
                cls.append(tie + [E(x, w)] + [pv3(x, w, z) for z in range(nF) if z not in (x, w)])
            for j_, Bj in enumerate(blocks):
                if nb[j_][0] != r: continue
                if x in blk and (blk[x] == j_ or nb[j_][1] == blk[x]): continue
                cls.append(tie + [E(x, w) for w in Bj])
        for i, (d, p) in enumerate(nb):
            if d != r: continue
            mate7 = p is not None and nb[p][0] == r
            hb = [w for w in blocks[i] if w in hi]
            if 1 + mate7 + len(hb) != k: continue
            ines = [E(a, b) for a, b in itertools.combinations(hb, 2)]
            conds = [[]] if (mate7 or P == 0) else [[-e_] for e_ in ines]
            for w in H:
                if w in blk and (blk[w] == i or (p is not None and blk[w] == p)): continue
                for cd in conds: cls.append(cd + [E(w, b) for b in blocks[i]])
    if (NEAR7S0 or S0FAR7) and k == 3:
        assert SAT5 and use6 and c_root == 0 and len(Rv) == 1 and Rv[0] not in hi
        def pv4(a_, b_, z_): return MV[('p', min(a_, b_), max(a_, b_), z_)]
        exs = []
        for x in H:
            Kx = pool.id(('K77', x)); qs = pool.id(('q77s', x))
            cntx = [pool.id(('s6', x, y)) for y in sorted(lo6) if y != x]
            if x in blk and nb[blk[x]][0] == dmin: cntx.append(satu[blk[x]])
            if NEAR7S0:
                z0 = pool.id(('z0x', x)); cls.append([z0] + cntx)     # no saturated neighbour -> z0
                tie = [-Kx, -qs, -z0]
                for w in H:
                    if w == x or (x in blk and w in blk and blk[x] == blk[w]): continue
                    cls.append(tie + [E(x, w)] + [pv4(x, w, z) for z in range(nF) if z not in (x, w)])
                for j_, Bj in enumerate(blocks):
                    if nb[j_][0] != r: continue
                    if x in blk and (blk[x] == j_ or nb[j_][1] == blk[x]): continue
                    cls.append(tie + [E(x, w) for w in Bj])
            if S0FAR7:
                exv = pool.id(('s0x', x)); exs.append(exv)
                c0 = 1 if (x in blk and nb[blk[x]][0] == r) else 0
                nbl = [E(x, y) for y in H if y != x]
                need = k - c0
                if need > len(nbl): cls.append([-exv])
                elif need > 0:
                    for cl in CardEnc.atleast(nbl, bound=need, vpool=pool, encoding=EncType.seqcounter).clauses:
                        cls.append([-exv] + cl)
                if P >= 1:     # x really lies in an all-r triangle
                    tvs = []
                    for y in H:
                        for z_ in H:
                            if x != y and x != z_ and y < z_:
                                tv = pool.id(('s0t', x, y, z_)); tvs.append(tv)
                                cls += [[-tv, E(x, y)], [-tv, E(x, z_)], [-tv, E(y, z_)]]
                    if c0: tvs += [E(x, w) for w in blocks[blk[x]] if w != x and w in hi]
                    cls.append([-exv] + tvs)
                for c_ in cntx: cls.append([-exv, -c_])          # no saturated neighbour
                fws = []
                for w in H:
                    if w == x or (x in blk and w in blk and blk[x] == blk[w]): continue
                    fw = pool.id(('s0fw', x, w)); fws.append(fw)
                    cls.append([-fw, -E(x, w)])
                    for z_ in range(nF):
                        if z_ not in (x, w): cls.append([-fw, -E(x, z_), -E(w, z_)])
                for j_, Bj in enumerate(blocks):
                    if nb[j_][0] != r: continue
                    if x in blk and (blk[x] == j_ or nb[j_][1] == blk[x]): continue
                    fw = pool.id(('s0fwu', x, j_)); fws.append(fw)
                    for w in Bj: cls.append([-fw, -E(x, w)])
                cls.append([-exv] + fws)
        for i, (d, p) in enumerate(nb):
            if d != r: continue
            mate7 = p is not None and nb[p][0] == r
            hb = [w for w in blocks[i] if w in hi]
            if 1 + mate7 + len(hb) != k: continue
            if p is not None and nb[p][0] == dmin and all(ex_ == 1 for ex_ in pats[p]):
                continue          # the mate is a saturated neighbour of u_i
            ines = [E(a, b) for a, b in itertools.combinations(hb, 2)]
            uncond = mate7 or P == 0
            cntu = [sv(w) for w in blocks[i] if w in lo6]
            wset = [w for w in H if not (w in blk and (blk[w] == i or (p is not None and blk[w] == p)))]
            if NEAR7S0:
                z0 = pool.id(('z0u', i)); cls.append([z0] + cntu)
                conds = [[-z0]] if uncond else [[-z0, -e_] for e_ in ines]
                for w in wset:
                    for cd in conds: cls.append(cd + [E(w, b) for b in blocks[i]])
            if S0FAR7:
                exv = pool.id(('s0u', i)); exs.append(exv)
                if not uncond: cls.append([-exv] + ines)
                for c_ in cntu: cls.append([-exv, -c_])
                fws = []
                for w in wset:
                    fw = pool.id(('s0fb', i, w)); fws.append(fw)
                    for b_ in blocks[i]: cls.append([-fw, -E(w, b_)])
                cls.append([-exv] + fws)
        if S0FAR7: cls.append(exs)
    if C5 and k == 3:
        cls += c5_clauses(pats, nb, blocks, Rv, E, dmin, r, nF, pool, hi, blk, k, P, H, C5)
    return cls

def nr6_clauses(pats, nb, blocks, Rv, E, dmin, r, nF, pool):
    """Case A of a split: no vertex of degree dmin whose neighbours all have degree dmin+1 lies in
    exactly one triangle (such a vertex has no vertex at distance 3; case B is handled with that
    vertex as the root).  So: such a vertex lies in >= 2 triangles."""
    from pysat.card import CardEnc, EncType
    groups = blocks + [Rv]
    lo = set()
    for g, pat in zip(groups, pats):
        for w, ex in zip(g, pat):
            if ex == 0: lo.add(w)
    blk = {}
    for bi, B in enumerate(blocks):
        for w in B: blk[w] = bi
    cls = []
    for y in sorted(lo):
        if y in blk and nb[blk[y]][0] == dmin: continue          # neighbour u_i has degree dmin
        anylo = [E(y, w) for w in sorted(lo) if w != y]            # some neighbour of degree dmin
        ms = [MV[('m', y, w)] for w in range(nF) if w != y]   # matched-neighbour indicators of enc.build
        if y in blk: ms.append(MV[('mu', y)])
        for cl in CardEnc.atleast(ms, bound=4, vpool=pool, encoding=EncType.seqcounter).clauses:
            cls.append(cl + anylo)
    for i, (d, p) in enumerate(nb):
        if d != dmin: continue
        if p is not None and nb[p][0] == dmin: continue
        if any(ex == 0 for ex in pats[i]): continue
        need = 2 - (1 if p is not None else 0)
        ins = [E(a, b) for a, b in itertools.combinations(blocks[i], 2)]
        if need > 0:
            cls += CardEnc.atleast(ins, bound=need, vpool=pool, encoding=EncType.seqcounter).clauses
    return cls

def cube_clauses(pats, nb, blocks, Rv, E, ge, dmin, r, nF, pool, zch=None):
    """pats: one excess pattern (tuple) per group (blocks + [R])."""
    cls = []
    groups = blocks + [Rv]
    for g, pat in zip(groups, pats):
        for w, ex in zip(g, pat):
            for kk in range(dmin + 1, (RMAX or r) + 1):
                cls.append([ge[(w, kk)] if ex >= kk - dmin else -ge[(w, kk)]])
    if (RMAX or r) == dmin + 2 and TIGHT:
        # a vertex of degree dmin+2 (the maximum degree) attains equality in the counting bound of L2/L4, so all its
        # neighbours have degree dmin: no edge between it and a vertex of larger degree.
        exc = {}
        for g, pat in zip(groups, pats):
            for w, ex in zip(g, pat): exc[w] = ex
        for a_ in range(nF):
            for b_ in range(a_ + 1, nF):
                if (exc[a_] == 2 and exc[b_] >= 1) or (exc[b_] == 2 and exc[a_] >= 1):
                    cls.append([-E(a_, b_)])
    if USE_P77 and r == dmin + 1:
        cls += p77_clauses(pats, nb, blocks, Rv, E, dmin, r, nF, pool)
    if NOSAT:
        # every degree-dmin vertex has >= NOSAT degree-dmin neighbours (NOSAT = 1: no saturated vertex)
        assert r == dmin + 1
        lo = [w for g, pat in zip(groups, pats) for w, ex in zip(g, pat) if ex == 0]
        bl = {w: i for i, B in enumerate(blocks) for w in B}
        for y in lo:
            c_ = 1 if (y in bl and nb[bl[y]][0] == dmin) else 0
            need = NOSAT - c_
            ls = [E(y, w) for w in lo if w != y]
            if need <= 0: continue
            if need > len(ls): cls.append([]); continue
            cls += CardEnc.atleast(ls, bound=need, vpool=pool, encoding=EncType.seqcounter).clauses
        for i, (d, p) in enumerate(nb):
            if d != dmin: continue
            c_ = (1 if (p is not None and nb[p][0] == dmin) else 0) + sum(1 for ex in pats[i] if ex == 0)
            if c_ < NOSAT: cls.append([])
    if AMAX is not None:
        # some degree-dmin vertex has <= AMAX degree-dmin neighbours (with --amin AMAX: a = AMAX exactly)
        lo = [w for g, pat in zip(groups, pats) for w, ex in zip(g, pat) if ex == 0]
        bl = {w: i for i, B in enumerate(blocks) for w in B}
        ors = []
        const_ok = False
        for i, (d, p) in enumerate(nb):
            if d != dmin: continue
            c_ = (1 if (p is not None and nb[p][0] == dmin) else 0) + sum(1 for ex in pats[i] if ex == 0)
            if c_ <= AMAX: const_ok = True
        if not const_ok:
            for y in lo:
                c_ = 1 if (y in bl and nb[bl[y]][0] == dmin) else 0
                if AMAX - c_ < 0: continue
                ls = [E(y, w) for w in lo if w != y]
                ex_ = pool.id(('amx', y)); ors.append(ex_)
                for cl in CardEnc.atmost(ls, bound=AMAX - c_, vpool=pool, encoding=EncType.seqcounter).clauses:
                    cls.append(cl + [-ex_])
            cls.append(ors)
    if NR6 and r == dmin + 1 and RMAX is None:
        cls += nr6_clauses(pats, nb, blocks, Rv, E, dmin, r, nF, pool)
    chosen = set()
    if zch is not None:
        # split on the row of the single vertex z of R (distance 3 from the root): z has at most one
        # neighbour in each block (two would give a 4-cycle through u_i) and none elsewhere.  zch[i]
        # says whether that neighbour has degree dmin+1 ('h'), degree dmin ('l') or does not exist (None);
        # by symmetry inside a block it is the first vertex of its degree run.
        z = Rv[0]
        nbz = set()
        for i, B in enumerate(blocks):
            if zch[i] == '-': continue
            want = 1 if zch[i] == 'h' else 0
            tgt = [w for w, ex in zip(B, pats[i]) if ex == want][0]
            nbz.add(tgt); chosen.add(tgt)
        for w in range(nF):
            if w != z: cls.append([E(z, w)] if w in nbz else [-E(z, w)])
    perms = []
    for g, pat in zip(groups, pats):
        for t in range(len(g) - 1):
            if pat[t] == pat[t+1] and g[t] not in chosen:
                perms.append({g[t]: g[t+1], g[t+1]: g[t]})
    def unit_swap(i, j):
        m = {}
        for a, b in zip(blocks[i], blocks[j]): m[a] = b; m[b] = a
        return m
    for i, (d, p) in enumerate(nb):
        if p is not None and p > i and nb[p][0] == d and pats[i] == pats[p] and (zch is None or zch[i] == zch[p]):
            perms.append(unit_swap(i, p))
    pidx = [i for i, (d, p) in enumerate(nb) if p is not None and p > i]
    for i, k in zip(pidx, pidx[1:]):
        if (nb[i][0], nb[i+1][0]) == (nb[k][0], nb[k+1][0]) and (pats[i], pats[i+1]) == (pats[k], pats[k+1]) \
                and (zch is None or (zch[i], zch[i+1]) == (zch[k], zch[k+1])):
            m = unit_swap(i, k); m.update(unit_swap(i+1, k+1)); perms.append(m)
    sidx = [i for i, (d, p) in enumerate(nb) if p is None]
    for i, j in zip(sidx, sidx[1:]):
        if nb[i][0] == nb[j][0] and pats[i] == pats[j] and (zch is None or zch[i] == zch[j]):
            perms.append(unit_swap(i, j))
    for t, m in enumerate(perms):
        cls += lex_clauses(m, nF, E, pool, t)
    return cls

ST = {}

def jsplit_clauses(pats, kk, blocks, Rv, E, nF, pool):
    """Case kk of a split on K = the largest number of degree-(dmin+1) neighbours of a
    degree-(dmin+1) vertex (all such vertices lie in F here: every root neighbour has degree dmin).
    Case kk: every such vertex has <= kk of them, and some vertex has >= kk.  The cases kk = 0..4
    cover everything because K <= 4 by the counting bound (L7)."""
    from pysat.card import CardEnc, EncType
    groups = blocks + [Rv]
    h7 = [w for g, pat in zip(groups, pats) for w, ex in zip(g, pat) if ex == 1]
    cls = []; ors = []
    for x in h7:
        lits = [E(x, y) for y in h7 if y != x]
        if kk < len(lits):
            cls += CardEnc.atmost(lits, bound=kk, vpool=pool, encoding=EncType.seqcounter).clauses
        if kk >= 1:
            gx = pool.id(('js', x)); ors.append(gx)
            if kk > len(lits): cls.append([-gx]); continue
            for cl in CardEnc.atleast(lits, bound=kk, vpool=pool, encoding=EncType.seqcounter).clauses:
                cls.append(cl + [-gx])
    if kk >= 1: cls.append(ors)
    return cls

def solve_cube(base, nv0, nc0, proof, timeout, job):
    j, pats = job
    g = ST
    extra = []
    if isinstance(pats, tuple) and len(pats) == 3 and pats[0] == 'JS':
        _, pats, kk = pats
        extra = jsplit_clauses(pats, kk, g['blocks'], g['Rv'], g['E'], g['nF'], IDPool(start_from=nv0 + 200000))
    zch = None
    if isinstance(pats, tuple) and len(pats) == 3 and pats[0] == 'Z':
        _, pats, zch = pats
    if isinstance(pats, tuple) and len(pats) == 2 and isinstance(pats[1], list):
        pats, lits = pats; extra = [[l] for l in lits]
    cls = extra + cube_clauses(pats, g['nb'], g['blocks'], g['Rv'], g['E'], g['ge'], g['dmin'], g['r'], g['nF'],
                       IDPool(start_from=nv0 + 1), zch=zch)
    fn = f'{base}_q{j:07d}.cnf'
    nv = max([nv0] + [abs(l) for c in cls for l in c])
    with open(base + '.cnf') as f:
        f.readline(); body = f.read()
    with open(fn, 'w') as f:
        f.write(f'p cnf {nv} {nc0 + len(cls)}\n'); f.write(body)
        for c in cls: f.write(' '.join(map(str, c)) + ' 0\n')
    solver = os.environ.get('CSOLVER', 'kissat')
    cmd = [SOLV + '/' + solver, '-q'] + os.environ.get('CARGS', '').split() + [fn]
    if proof:
        cmd = [SOLV + '/' + solver, '-q'] + (['--no-binary'] if solver == 'kissat' else []) + [fn, fn[:-4] + '.drat']
    t0 = time.time()
    try:
        rr = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout); code = rr.returncode
    except subprocess.TimeoutExpired:
        code = -1
    if not proof: os.remove(fn)
    return {'cube': j, 'result': {10: 'SAT', 20: 'UNSAT'}.get(code, 'UNKNOWN'), 'time': round(time.time() - t0, 2)}

def unit_gens(nb, vec):
    """generators (as permutations of unit indices) of the unit swaps that fix the count vector"""
    r = len(nb); gens = []
    def sw(pairs_):
        p = list(range(r + 1))
        for a_, b_ in pairs_: p[a_] = b_; p[b_] = a_
        return p
    for i, (d, p) in enumerate(nb):
        if p is not None and p > i and nb[p][0] == d and vec[i] == vec[p]:
            gens.append(sw([(i, p)]))
    pidx = [i for i, (d, p) in enumerate(nb) if p is not None and p > i]
    for i, k in zip(pidx, pidx[1:]):
        if (nb[i][0], nb[i+1][0]) == (nb[k][0], nb[k+1][0]) and (vec[i], vec[i+1]) == (vec[k], vec[k+1]):
            gens.append(sw([(i, k), (i+1, k+1)]))
    sidx = [i for i, (d, p) in enumerate(nb) if p is None]
    for i, j in zip(sidx, sidx[1:]):
        if nb[i][0] == nb[j][0] and vec[i] == vec[j]:
            gens.append(sw([(i, j)]))
    return gens

def is_canonical(pats, gens):
    """True if pats is the lexicographically largest member of its orbit under the group
    generated by gens (pats[t] moves to position perm[t])."""
    seen = {tuple(pats)}; todo = [tuple(pats)]
    while todo:
        cur = todo.pop()
        for g in gens:
            nxt = [None] * len(cur)
            for t in range(len(cur)): nxt[g[t]] = cur[t]
            nxt = tuple(nxt)
            if nxt not in seen:
                if nxt > tuple(pats): return False
                seen.add(nxt); todo.append(nxt)
    return True

def count_vectors_rmax(nb, blocks, Rv, total, k, r, tight=True):
    """count vectors when the root has degree r = dmin+1 but F may contain degree r+1 vertices:
    a block of a degree-r neighbour holds no degree-(r+1) vertex (such a vertex has only
    degree-dmin neighbours) and at most k - c0 degree-r vertices (first root rule); other blocks
    and R carry excess 0..2 per vertex.  Same ordering rules on interchangeable units as count_vectors."""
    sizes = [len(B) for B in blocks]
    caps = []
    for i, (d, p) in enumerate(nb):
        if d == r and tight:
            c0 = 1 + (1 if (p is not None and nb[p][0] == r) else 0)
            caps.append(min(sizes[i], k - c0))
        else:
            caps.append(2 * sizes[i])
    rng = [range(0, max(c, -1) + 1) for c in caps] + [range(0, 2 * len(Rv) + 1)]
    out = []
    for vec in itertools.product(*rng):
        if sum(vec) != total: continue
        ok = True
        for i, (d, p) in enumerate(nb):
            if p is not None and p > i and nb[p][0] == d and vec[i] < vec[p]: ok = False
        pidx = [i for i, (d, p) in enumerate(nb) if p is not None and p > i]
        for i, j in zip(pidx, pidx[1:]):
            if (nb[i][0], nb[i+1][0]) == (nb[j][0], nb[j+1][0]) and (vec[i], vec[i+1]) < (vec[j], vec[j+1]): ok = False
        sidx = [i for i, (d, p) in enumerate(nb) if p is None]
        for i, j in zip(sidx, sidx[1:]):
            if nb[i][0] == nb[j][0] and vec[i] < vec[j]: ok = False
        if ok: out.append(vec)
    return out

def make_jobs(n, e, ci):
    cfg = configs(n, e, rmax=RMAX)[ci]
    cnf, info, E, nb, blocks, Rv = build(n, e, cfg, symbreak=False, unitsym=False, rmax=RMAX, farcap=FARCAP)
    r = cfg['r']; dmin = info['dmin']; ge = info['ge']; nF = info['nF']
    MV.clear(); MV.update(info['mvar'])
    assert r in (dmin + 1, dmin + 2)
    assert RMAX is None or (r == dmin + 1 and RMAX == dmin + 2)
    total = 2*e - n*dmin - (r - dmin) - sum(d - dmin for d, _ in nb)
    k = sum(1 for d, _ in nb if d == r)
    global TIGHT
    D = RMAX or r
    TIGHT = (1 + D + D*(dmin - 1) - 2*(D // 2) == n)
    if RMAX is not None:
        vecs = count_vectors_rmax(nb, blocks, Rv, total, k, r, TIGHT)
    elif r == dmin + 1:
        vecs = count_vectors(nb, blocks, Rv, total, k, r)
    else:
        vecs = count_vectors(nb, blocks, Rv, total, 10**9, r, mult=2)
    groups = blocks + [Rv]
    maxes = [(1 if (RMAX is not None and TIGHT and nb[i][0] == r) else (RMAX or r) - dmin) for i in range(len(nb))] + [(RMAX or r) - dmin]
    pool = IDPool(start_from=cnf.nv + 1)
    jobs = []; meta = {}
    for j, vec in enumerate(vecs):
        per = [patterns(c, len(g), mx) for g, c, mx in zip(groups, vec, maxes)]
        combos = list(itertools.product(*per))
        gens = unit_gens(nb, vec)
        for q, pats in enumerate(combos):
            if gens and not is_canonical(pats, gens):
                continue   # a unit swap fixing vec maps it to a lexicographically larger combination
            if MRANGE is not None:
                m2 = sum(1 for p_ in pats for x_ in p_ if x_ == 2)
                if not (MRANGE[0] <= m2 <= MRANGE[1]): continue
            jid = j if (r == dmin + 1 and RMAX is None) else j*1000 + q
            assert r == dmin + 2 or RMAX is not None or len(combos) == 1
            jobs.append((jid, pats)); meta[jid] = (vec, pats)
    return cnf, info, E, nb, blocks, Rv, ge, dmin, r, nF, pool, jobs, meta

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int); ap.add_argument('e', type=int); ap.add_argument('cfg', type=int); ap.add_argument('out')
    ap.add_argument('--jobs', type=int, default=4); ap.add_argument('--timeout', type=float, default=36000)
    ap.add_argument('--proof', action='store_true'); ap.add_argument('--list', action='store_true')
    ap.add_argument('--only', default=None, help='comma list of count-vector indices (all their sub-cubes)')
    ap.add_argument('--jsplit', action='store_true', help='split every cube on K (r = dmin+2 only); id = 10*id + K')
    ap.add_argument('--jk', default='0,1,2,3,4', help='with --jsplit: which values of K to run')
    ap.add_argument('--rmax', type=int, default=None, help='largest degree in F (Delta = rmax > root degree)')
    ap.add_argument('--mrange', default=None, help='lo,hi: allowed number of degree-rmax vertices in F')
    ap.add_argument('--write', action='store_true', help='only write the cube CNF files (kept) and exit')
    ap.add_argument('--nr6', action='store_true', help='case A: no rigid degree-dmin vertex (see nr6_clauses)')
    ap.add_argument('--typea', default=None, choices=['A', 'A1', 'NA'], help='fourth root rule: candidates must have all (A) / not all (NA) degree-r neighbours matched')
    ap.add_argument('--zsplit', action='store_true', help='split each cube on the row of the single R vertex; id = 1000*id + branch')
    ap.add_argument('--exist0', action='store_true', help="case M': some tied candidate has no saturated neighbour (with --satmax)")
    ap.add_argument('--near7s0', action='store_true', help='k=3 sat5 c_root=0 far-dmin cubes: case all saturation-free tied candidates near')
    ap.add_argument('--s0far7', action='store_true', help='k=3 sat5 c_root=0 far-dmin cubes: case some saturation-free tied candidate has a far degree-r vertex')
    ap.add_argument('--nosat', action='store_true', help='case N0: no saturated degree-dmin vertex anywhere')
    ap.add_argument('--amax', type=int, default=None, help='some degree-dmin vertex has <= AMAX degree-dmin neighbours')
    ap.add_argument('--amin', type=int, default=0, help='every degree-dmin vertex has >= AMIN degree-dmin neighbours')
    ap.add_argument('--near7', action='store_true', help='case Z6 (test): every tied candidate has all degree-r vertices within distance 2')
    ap.add_argument('--c5', type=int, default=0, help='experiment: rule 5 = fewest degree-dmin neighbours with >= C5 degree-r neighbours')
    ap.add_argument('--minj', action='store_true', help='experiment: rule 5 = min J (see MINJ), no sat rule')
    ap.add_argument('--mcase', action='store_true', help='with --sat5, only cubes whose root has no saturated neighbour: add "some tied candidate has a saturated neighbour"')
    ap.add_argument('--satmax', action='store_true', help='k = 3: rule 5 = most saturated neighbours, rule 6 = far rule (with --far6)')
    ap.add_argument('--sat5', action='store_true', help='k = 3: saturated-neighbour rule as rule 5, no far rule')
    ap.add_argument('--sat6', action='store_true', help='sixth root rule for k = 4 (see SAT6)')
    ap.add_argument('--far6', action='store_true', help='fifth root rule (see FAR6)')
    ap.add_argument('--far', action='store_true', help='capacity constraints also count vertices at distance >= 3')
    ap.add_argument('--p77', action='store_true', help='add the third root tie-break (all-r triangles)')
    ap.add_argument('--ids', default=None, help='comma list of exact cube ids')
    ap.add_argument('--rows', default='', help='split the selected cubes on the full rows of these F vertices')
    ap.add_argument('--log', default=None); ap.add_argument('--done', default=None)
    a = ap.parse_args()
    os.makedirs(a.out, exist_ok=True)
    global USE_P77, RMAX, MRANGE, FARCAP
    USE_P77 = a.p77
    FARCAP = a.far
    global NR6, TYPEA
    NR6 = a.nr6
    TYPEA = a.typea
    global FAR6
    FAR6 = a.far6
    global SAT6, SAT5
    SAT6 = a.sat6 or a.sat5
    SAT5 = a.sat5
    global SATMAX
    SATMAX = a.satmax
    global MCASE
    MCASE = a.mcase
    global MINJ
    MINJ = a.minj
    global C5
    C5 = a.c5
    global EXIST0
    EXIST0 = a.exist0
    global NEAR7S0, S0FAR7
    NEAR7S0 = a.near7s0; S0FAR7 = a.s0far7
    global NOSAT
    NOSAT = max(1 if a.nosat else 0, a.amin)
    global AMAX
    AMAX = a.amax
    global NEAR7
    NEAR7 = a.near7
    assert not MCASE or SAT5
    if SATMAX: SAT6 = True
    assert not (SAT5 and SATMAX)
    assert TYPEA is None or USE_P77
    RMAX = a.rmax
    MRANGE = tuple(int(x) for x in a.mrange.split(',')) if a.mrange else None
    cnf, info, E, nb, blocks, Rv, ge, dmin, r, nF, pool, jobs, meta = make_jobs(a.n, a.e, a.cfg)
    mult = 1 if (r == dmin + 1 and RMAX is None) else 1000
    if a.only is not None:
        keep = set(int(x) for x in a.only.split(','))
        jobs = [jb for jb in jobs if jb[0] // mult in keep]
    if a.ids is not None:
        keep = set(int(x) for x in a.ids.split(','))
        jobs = [jb for jb in jobs if jb[0] in keep]
    if a.done and os.path.exists(a.done):
        fin = set(json.loads(l)['cube'] for l in open(a.done) if json.loads(l)['result'] == 'UNSAT')
        jobs = [jb for jb in jobs if jb[0] not in fin]
    if os.environ.get("SHUF"):
        import random as _r; _r.Random(int(os.environ["SHUF"])).shuffle(jobs)   # interleave slow and fast cubes
    ST.update(nb=nb, blocks=blocks, Rv=Rv, E=E, ge=ge, dmin=dmin, r=r, nF=nF)
    if a.zsplit:
        assert len(Rv) == 1 and r == dmin + 1 and RMAX is None
        k_ = sum(1 for d, _ in nb if d == r)
        newjobs = []
        for (jid, pats) in jobs:
            zex = pats[-1][0]
            opts = []
            for i in range(len(blocks)):
                o = []
                if any(x_ == 1 for x_ in pats[i]): o.append('h')
                if any(x_ == 0 for x_ in pats[i]): o.append('l')
                opts.append(o)
            nz = dmin + zex
            gens = unit_gens(nb, meta[jid][0])
            b = 0
            for miss in ([None] if nz == len(blocks) else range(len(blocks))):
                per = [(o if i != miss else ['-']) for i, o in enumerate(opts)]
                for ch in itertools.product(*per):
                    b += 1
                    if zex == 1 and sum(1 for c_ in ch if c_ == 'h') > k_: continue   # first root rule for z
                    chx = tuple(ch) + ('R',)
                    if gens and not is_canonical(chx, gens): continue
                    sid = jid * 1000 + b
                    newjobs.append((sid, ('Z', pats, tuple(ch)))); meta[sid] = meta[jid]
        jobs = newjobs
    if a.jsplit:
        JK = [int(x) for x in a.jk.split(',')]
        assert r == dmin + 2 and all(d == dmin for d, _ in nb)
        newjobs = []
        for (jid, pats) in jobs:
            for kk in JK:
                newjobs.append((jid * 10 + kk, ('JS', pats, kk))); meta[jid * 10 + kk] = meta[jid]
        jobs = newjobs
    if a.rows:
        # split each selected cube on the neighbourhoods (inside F) of the given vertices; branches
        # refuted by unit propagation are dropped (they are UNSAT), the rest become sub-cubes with
        # id = cube id * 100000 + branch number and the row literals as extra units.
        from pysat.solvers import Solver
        rows = [int(x) for x in a.rows.split(',')]
        newjobs = []
        for (jid, pats) in jobs:
            cls = cube_clauses(pats, nb, blocks, Rv, E, ge, dmin, r, nF, IDPool(start_from=cnf.nv + 1))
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
            s_.delete()
            for q, lits in enumerate(cur_list):
                sid = jid * 100000 + q
                newjobs.append((sid, (pats, lits))); meta[sid] = meta[jid]
        jobs = newjobs
    base = os.path.join(a.out, f'n{a.n}e{a.e}_c{a.cfg:03d}_v4')
    cnf.to_file(base + '.cnf')
    print('config', a.cfg, configs(a.n, a.e)[a.cfg], 'cubes', len(jobs), flush=True)
    if a.list: return
    if a.write:
        json.dump([E(p_, q_) for p_ in range(nF) for q_ in range(p_ + 1, nF)], open(base + '_fvars.json', 'w'))
        for jb in jobs:
            j_, pats_ = jb
            g = ST; extra = []
            if isinstance(pats_, tuple) and len(pats_) == 3 and pats_[0] == 'JS':
                _, pats_, kk = pats_
                extra = jsplit_clauses(pats_, kk, g['blocks'], g['Rv'], g['E'], g['nF'], IDPool(start_from=cnf.nv + 200000))
            zch_ = None
            if isinstance(pats_, tuple) and len(pats_) == 3 and pats_[0] == 'Z':
                _, pats_, zch_ = pats_
            if isinstance(pats_, tuple) and len(pats_) == 2 and isinstance(pats_[1], list):
                pats_, lits = pats_; extra = [[l] for l in lits]
            cls = extra + cube_clauses(pats_, nb, blocks, Rv, E, ge, dmin, r, nF, IDPool(start_from=cnf.nv + 1), zch=zch_)
            nv = max([cnf.nv] + [abs(l) for c in cls for l in c])
            with open(f'{base}_q{j_:07d}.cnf', 'w') as f:
                f.write(f'p cnf {nv} {len(cnf.clauses) + len(cls)}\n')
                for c in cnf.clauses + cls: f.write(' '.join(map(str, c)) + ' 0\n')
            print('wrote', f'{base}_q{j_:07d}.cnf', flush=True)
        return
    log = open(a.log if a.log else base + '_cubes4.jsonl', 'a')
    summ = {}; t0 = time.time()
    with ProcessPoolExecutor(a.jobs) as ex:
        futs = [ex.submit(solve_cube, base, cnf.nv, len(cnf.clauses), a.proof, a.timeout, jb) for jb in jobs]
        for fu in as_completed(futs):
            rec = fu.result()
            rec['vec'], rec['pat'] = meta[rec['cube']]
            log.write(json.dumps(rec) + '\n'); log.flush()
            summ[rec['result']] = summ.get(rec['result'], 0) + 1
            print(rec['cube'], rec['vec'], rec['result'], rec['time'], flush=True)
    print('done', summ, 'wall', round(time.time() - t0, 1), flush=True)

if __name__ == '__main__':
    main()
