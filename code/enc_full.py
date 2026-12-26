#!/usr/bin/env python3
"""Whole-graph CNF for SAT Modulo Symmetries (SMS, smsg): is there a C4-free graph with
n vertices and exactly e edges?  Edge variables are 1..C(n,2) in the order of
itertools.combinations(range(n), 2) (the order smsg expects).  Symmetry is broken by smsg
(lexicographically minimal adjacency matrix), so no structure is fixed here.

Necessary conditions encoded:
 * every pair of vertices has at most one common neighbour (C4-free);
 * degrees in [dmin, dmax], dmin = e - ex(n-1); dmax from the neighbourhood count;
 * removing 2 or 3 vertices leaves at most ex(n-2), ex(n-3) edges (pairs, triangles);
 * total edges = e, and sum of degree excesses = 2e - n*dmin;
 * capacity: for each x, sum_{y~x}(d_y-1) - 2t(x) <= n-1-d_x  (t(x) = triangles at x).
usage: enc_full.py n e out.cnf [dmax]"""
import sys, os, itertools
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool, CNF
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exvals import EX

def build_full(n, e, dmax=None, ex=EX, cap=True):
    dmin = max(0, e - ex[n-1])
    if dmax is None:
        # x of degree D: 1 + D + sum (d_y - 1) - 2t <= n with d_y >= dmin, t <= D/2
        dmax = n - 1
        while 1 + dmax + dmax*(dmin-1) - 2*(dmax//2) > n: dmax -= 1
    pool = IDPool()
    V = range(n)
    for u, v in itertools.combinations(V, 2): pool.id(('e', u, v))
    def E(a, b):
        return pool.id(('e', min(a, b), max(a, b)))
    cnf = CNF()
    # common neighbour literals and AMO per pair
    def P(a, b, z):
        return pool.id(('p', min(a, b), max(a, b), z))
    for a, b in itertools.combinations(V, 2):
        ps = []
        for z in V:
            if z in (a, b): continue
            p = P(a, b, z)
            cnf.append([-p, E(a, z)]); cnf.append([-p, E(b, z)]); cnf.append([p, -E(a, z), -E(b, z)])
            ps.append(p)
        cnf.extend(CardEnc.atmost(ps, bound=1, vpool=pool, encoding=EncType.seqcounter).clauses)
    ge = {}
    for w in V:
        lits = [E(w, x) for x in V if x != w]
        if dmin > 0:
            cnf.extend(CardEnc.atleast(lits, bound=dmin, vpool=pool, encoding=EncType.seqcounter).clauses)
        cnf.extend(CardEnc.atmost(lits, bound=dmax, vpool=pool, encoding=EncType.seqcounter).clauses)
        for k in range(dmin+1, dmax+1):
            g = pool.id(('g', w, k)); ge[(w, k)] = g
            for cl in CardEnc.atleast(lits, bound=k, vpool=pool, encoding=EncType.seqcounter).clauses: cnf.append(cl + [-g])
            for cl in CardEnc.atmost(lits, bound=k-1, vpool=pool, encoding=EncType.seqcounter).clauses: cnf.append(cl + [g])
        for k in range(dmin+2, dmax+1):
            cnf.append([-ge[(w, k)], ge[(w, k-1)]])
    exc = lambda w: [ge[(w, k)] for k in range(dmin+1, dmax+1)]
    # total edges and total excess
    cnf.extend(CardEnc.equals([E(a, b) for a, b in itertools.combinations(V, 2)], bound=e, vpool=pool, encoding=EncType.totalizer).clauses)
    tot = 2*e - n*dmin
    allx = [l for w in V for l in exc(w)]
    if 0 <= tot <= len(allx) and allx:
        cnf.extend(CardEnc.equals(allx, bound=tot, vpool=pool, encoding=EncType.totalizer).clauses)
    # pair deletion: d_a + d_b - [ab] >= e - ex(n-2): only handled when requirement on excess <= 1
    need2 = e - ex[n-2]
    for a, b in itertools.combinations(V, 2):
        for adj in (0, 1):
            nd = need2 + adj - 2*dmin
            if nd <= 0: continue
            if nd == 1 and dmax > dmin:
                cnf.append([ge[(a, dmin+1)], ge[(b, dmin+1)]] + ([-E(a, b)] if adj else [E(a, b)]))
            elif nd >= 2:
                pass  # (not needed for the cases used)
    # triangle deletion: d_a+d_b+d_c-3 >= e - ex(n-3)
    nd3 = e - ex[n-3] + 3 - 3*dmin
    if nd3 >= 1 and dmax > dmin:
        for a, b, c in itertools.combinations(V, 3):
            tri = [-E(a, b), -E(b, c), -E(a, c)]
            cnf.append(tri + [ge[(a, dmin+1)], ge[(b, dmin+1)], ge[(c, dmin+1)]])
            if nd3 >= 2 and dmax >= dmin+2:
                for x, y, z in ((a, b, c), (b, a, c), (c, a, b)):
                    cnf.append(tri + [ge[(x, dmin+2)], ge[(y, dmin+1)], ge[(z, dmin+1)]])
    # capacity constraint
    if cap and dmax > dmin:
        for x in V:
            terms = []; nneg = 0
            for y in V:
                if y == x: continue
                for gl in exc(y):
                    a = pool.id(('ca', x, y, gl)); cnf.append([-E(x, y), -gl, a]); terms.append(a)
                m = pool.id(('m', x, y))
                cnf.append([-m, E(x, y)])
                cnf.append([-m] + [P(x, y, z) for z in V if z not in (x, y)])
                terms.append(-m); nneg += 1
            for j in range(0, dmax - dmin + 1):
                rhs = n - 1 - dmin*(dmin + j) + nneg
                cond = [] if j == 0 else [-ge[(x, dmin + j)]]
                if rhs < 0: cnf.append(cond); continue
                if rhs >= len(terms): continue
                for cl in CardEnc.atmost(terms, bound=rhs, vpool=pool, encoding=EncType.seqcounter).clauses:
                    cnf.append(cl + cond)
    return cnf, {'dmin': dmin, 'dmax': dmax, 'nvars': pool.top, 'nclauses': len(cnf.clauses)}

if __name__ == '__main__':
    n, e, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    dmax = int(sys.argv[4]) if len(sys.argv) > 4 else None
    cnf, info = build_full(n, e, dmax)
    cnf.to_file(out)
    print(info)
