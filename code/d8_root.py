#!/usr/bin/env python3
"""Maximum degree dmin+2 version of d6_root.py (for n = 41, e = 133: degrees 6, 7, 8 with 1 <= n8 <= MMAX).

Root y = a vertex of degree dmin with the fewest (a) degree-dmin neighbours; on ties the most triangles
(--tmax).  Only a in AS (default 0,1) is searched: the case a >= 2 is handled by the degree-7 root cubes of
cubes4.py with --amin 2.
Degrees: every vertex has degree in [dmin, dmin+2]; n_{dmin+1} + 2 n_{dmin+2} = 2e - n dmin.
If the counting bound is tight for degree dmin+2 (1 + D2 + D2 (dmin-1) - 2 floor(D2/2) = n), a degree-(dmin+2)
vertex has only degree-dmin neighbours (L4); this is used when TIGHT.
Every degree-(dmin+1) vertex has <= J neighbours of degree dmin+1 (J = 4 always holds at n = 41 by L7).
Constraints otherwise as in d6_root.py, with excess 0/1/2 per vertex.
Cubes: per block and R the numbers (c8, c7) of degree dmin+2 / dmin+1 vertices; degrees sorted inside a group,
same-degree swaps broken by lex-leader; interchangeable root neighbours ordered by (c8, c7).
"""
import sys, os, json, time, itertools, argparse, subprocess
from concurrent.futures import ProcessPoolExecutor, as_completed
from pysat.formula import CNF, IDPool
from pysat.card import CardEnc, EncType
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from enc import EX

SOLV = os.path.expanduser('~/tools')


def params(n, e):
    dmin = e - EX[n - 1]; D1 = dmin + 1; D2 = dmin + 2
    tight = (1 + D2 + D2 * (dmin - 1) - 2 * (D2 // 2) == n)
    return dmin, D1, D2, tight


def configs(n, e, AS=(0, 1)):
    dmin, D1, D2, tight = params(n, e)
    out = []
    degs = [D1, D2]
    for a in AS:
        hi_n = dmin - a                    # root neighbours of degree D1 or D2
        for hs in itertools.combinations_with_replacement([D2, D1], hi_n):
            hs = list(hs)                  # sorted D2 first
            # enumerate pair types directly
            types = [(D2, D2), (D2, D1), (D1, D1), (D2, dmin), (D1, dmin), (dmin, dmin)]
            def rec(i, rem_h, rem_l, pairs):
                if i == len(types):
                    sing = sorted(rem_h, reverse=True) + [dmin] * rem_l
                    yield list(pairs), sing
                    return
                x, z = types[i]
                yield from rec(i + 1, rem_h, rem_l, pairs)
                cur_h = list(rem_h); cur_l = rem_l; cur = list(pairs)
                while True:
                    h2 = list(cur_h); l2 = cur_l; ok = True
                    for d in (x, z):
                        if d == dmin:
                            if l2 == 0: ok = False; break
                            l2 -= 1
                        else:
                            if d not in h2: ok = False; break
                            h2.remove(d)
                    if not ok: break
                    cur_h, cur_l = h2, l2; cur = cur + [(x, z)]
                    yield from rec(i + 1, cur_h, cur_l, cur)
            seen = set()
            for pairs, sing in rec(0, hs, a, []):
                key = (tuple(pairs), tuple(sing))
                if key in seen: continue
                seen.add(key)
                t = len(pairs)
                nbdeg = [x for p in pairs for x in p] + sing
                Bsum = sum(d - 1 for d in nbdeg) - 2 * t
                R = n - 1 - dmin - Bsum
                if R < 0: continue
                if tight:
                    if any(D2 in p and (p[0] > dmin and p[1] > dmin) for p in pairs): continue
                out.append({'a': a, 'pairs': pairs, 'singles': sing})
    # remove duplicates
    res = []
    for c in out:
        if c not in res: res.append(c)
    return res


def atleast_of(vs, k_):
    if k_ <= 0: return []
    if k_ > len(vs): return [[]]
    return [list(c) for c in itertools.combinations(vs, len(vs) - k_ + 1)]


def build(n, e, cfg, J, tmax, mmin, mmax):
    dmin, D1, D2, tight = params(n, e); r = dmin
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
    exu = [d - dmin for d, _ in nb]
    pool = IDPool()
    def E(x, z):
        if x > z: x, z = z, x
        return pool.id(('e', x, z))
    allpairs = [(x, z) for x in range(nF) for z in range(x + 1, nF)]
    for x, z in allpairs: E(x, z)
    cnf = CNF()
    for x, z in allpairs:
        if x in blk and z in blk and nb[blk[x]][1] == blk[z]:
            cnf.append([-E(x, z)])
    for x in range(nF):
        for B in blocks:
            Bx = [w for w in B if w != x]
            for w1, w2 in itertools.combinations(Bx, 2):
                cnf.append([-E(x, w1), -E(x, w2)])
    for p_, q_, s_, u_ in itertools.combinations(range(nF), 4):
        for (w1, w2, w3, w4) in ((p_, q_, s_, u_), (p_, q_, u_, s_), (p_, s_, q_, u_)):
            cnf.append([-E(w1, w2), -E(w2, w3), -E(w3, w4), -E(w4, w1)])
    off = {w: (1 if w in blk else 0) for w in range(nF)}
    g1 = {}; g2 = {}      # g1: degree >= D1, g2: degree = D2 (exact)
    for w in range(nF):
        lits = [E(w, x) for x in range(nF) if x != w]
        lo = dmin - off[w]; hi = D2 - off[w]
        cnf.extend(CardEnc.atleast(lits, bound=lo, vpool=pool, encoding=EncType.seqcounter).clauses)
        cnf.extend(CardEnc.atmost(lits, bound=hi, vpool=pool, encoding=EncType.seqcounter).clauses)
        for (gd, k_) in ((g1, D1 - off[w]), (g2, D2 - off[w])):
            gv = pool.id(('g', w, k_ + off[w])); gd[w] = gv
            for cl in CardEnc.atleast(lits, bound=k_, vpool=pool, encoding=EncType.seqcounter).clauses:
                cnf.append(cl + [-gv])
            for cl in CardEnc.atmost(lits, bound=k_ - 1, vpool=pool, encoding=EncType.seqcounter).clauses:
                cnf.append(cl + [gv])
        cnf.append([-g2[w], g1[w]])
    tot_ex = 2 * e - n * dmin
    exF = tot_ex - sum(exu)
    cnf.extend(CardEnc.equals([g1[w] for w in range(nF)] + [g2[w] for w in range(nF)], bound=exF, vpool=pool,
                              encoding=EncType.totalizer).clauses)
    # number of degree-D2 vertices in [mmin, mmax]
    m0 = sum(1 for d, _ in nb if d == D2)
    l2 = [g2[w] for w in range(nF)]
    if mmax - m0 < 0: cnf.append([])
    elif mmax - m0 < len(l2): cnf.extend(CardEnc.atmost(l2, bound=mmax - m0, vpool=pool, encoding=EncType.seqcounter).clauses)
    if mmin - m0 > 0: cnf.extend(CardEnc.atleast(l2, bound=mmin - m0, vpool=pool, encoding=EncType.seqcounter).clauses)
    eF = e - r - t - sum(len(B) for B in blocks)
    cnf.extend(CardEnc.equals([E(x, z) for x, z in allpairs], bound=eF, vpool=pool, encoding=EncType.totalizer).clauses)
    # degree-D2 vertices: only degree-dmin neighbours (tight counting bound)
    if tight:
        for x, z in allpairs:
            cnf.append([-E(x, z), -g2[x], -g1[z]]); cnf.append([-E(x, z), -g2[z], -g1[x]])
        for i, (d, p) in enumerate(nb):
            for w in blocks[i]:
                if d == D2: cnf.append([-g1[w]])
                elif d == D1: cnf.append([-g2[w]])
            if p is not None and ((d == D2 and nb[p][0] > dmin) or (nb[p][0] == D2 and d > dmin)): cnf.append([])
    # exact indicators
    d1v = {}   # degree exactly D1
    for w in range(nF):
        v = pool.id(('d1', w)); d1v[w] = v
        cnf.append([-v, g1[w]]); cnf.append([-v, -g2[w]]); cnf.append([v, -g1[w], g2[w]])
    yv = {}; lv = {}; ca1 = {}; ca2 = {}
    for w in range(nF):
        for x in range(nF):
            if x == w: continue
            v = pool.id(('y', w, x)); yv[(w, x)] = v           # x is a degree-D1 neighbour of w
            cnf.append([-E(w, x), -d1v[x], v]); cnf.append([-v, E(w, x)]); cnf.append([-v, d1v[x]])
            l = pool.id(('l', w, x)); lv[(w, x)] = l           # x is a degree-dmin neighbour
            cnf.append([-E(w, x), g1[x], l]); cnf.append([-l, E(w, x)]); cnf.append([-l, -g1[x]])
            c1 = pool.id(('c1', w, x)); ca1[(w, x)] = c1        # E and deg >= D1
            cnf.append([-E(w, x), -g1[x], c1]); cnf.append([-c1, E(w, x)]); cnf.append([-c1, g1[x]])
            c2 = pool.id(('c2', w, x)); ca2[(w, x)] = c2        # E and deg = D2
            cnf.append([-E(w, x), -g2[x], c2]); cnf.append([-c2, E(w, x)]); cnf.append([-c2, g2[x]])
    # J bound for degree-D1 vertices (counting degree-D1 neighbours)
    for w in range(nF):
        ys = [yv[(w, x)] for x in range(nF) if x != w]
        bound = J - (1 if (w in blk and nb[blk[w]][0] == D1) else 0)
        if bound < 0: cnf.append([-d1v[w]]); continue
        if bound < len(ys):
            for cl in CardEnc.atmost(ys, bound=bound, vpool=pool, encoding=EncType.seqcounter).clauses:
                cnf.append(cl + [-d1v[w]])
    for i, (d, p) in enumerate(nb):
        if d != D1: continue
        bound = J - (1 if (p is not None and nb[p][0] == D1) else 0)
        lits = [d1v[w] for w in blocks[i]]
        if bound < 0: cnf.append([])
        elif bound < len(lits):
            cnf.extend(CardEnc.atmost(lits, bound=bound, vpool=pool, encoding=EncType.seqcounter).clauses)
    # deletion bounds
    need3 = e - EX[n - 3]; nd3 = need3 + 3 - 3 * dmin
    need2 = e - EX[n - 2]; nd2a = need2 + 1 - 2 * dmin; nd2n = need2 - 2 * dmin
    assert nd3 <= 1 and nd2a <= 0 and nd2n <= 0, 'only the n = 41 deletion pattern is implemented'
    for (x, z) in pairs:
        if (x - dmin) + (z - dmin) < nd3: cnf.append([])
    if nd3 >= 1:
        for x, z, w in itertools.combinations(range(nF), 3):
            cnf.append([-E(x, z), -E(z, w), -E(x, w), g1[x], g1[z], g1[w]])
        for i, B in enumerate(blocks):
            if exu[i] >= 1: continue
            for w1, w2 in itertools.combinations(B, 2):
                cnf.append([-E(w1, w2), g1[w1], g1[w2]])
    # counting bound, F vertices: sum_{z in N(x)} exc(z) - #matched <= n - 1 - dmin d_x
    mvar = {}
    for x in range(nF):
        terms = []; const = 0; nneg = 0
        for z in range(nF):
            if z == x: continue
            terms += [ca1[(x, z)], ca2[(x, z)]]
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
        for dx, cond in ((dmin, []), (D1, [-d1v[x]]), (D2, [-g2[x]])):
            rhs = n - 1 - dmin * dx - const + nneg
            if rhs < 0: cnf.append(cond); continue
            if rhs >= len(terms): continue
            for cl in CardEnc.atmost(terms, bound=rhs, vpool=pool, encoding=EncType.seqcounter).clauses:
                cnf.append(cl + cond)
    for i, (d, p) in enumerate(nb):
        terms = []; nneg = 0
        const = exu[p] if p is not None else 0
        matched_const = 2 if p is not None else 0
        for x in blocks[i]:
            terms += [g1[x], g2[x]]
            mx = pool.id(('mb', i, x))
            cnf.append([-mx] + [E(x, w) for w in blocks[i] if w != x])
            terms.append(-mx); nneg += 1
        rhs = n - 1 - dmin * d - const + matched_const + nneg
        if rhs < 0: cnf.append([])
        elif rhs < len(terms):
            cnf.extend(CardEnc.atmost(terms, bound=rhs, vpool=pool, encoding=EncType.seqcounter).clauses)
    if sum(exu) - 2 * t > n - 1 - dmin * dmin: cnf.append([])
    # root rule
    tie = {}
    for w in range(nF):
        ls = [lv[(w, x)] for x in range(nF) if x != w]
        c = 1 if (w in blk and nb[blk[w]][0] == dmin) else 0
        if a - c > 0:
            for cl in CardEnc.atleast(ls, bound=a - c, vpool=pool, encoding=EncType.seqcounter).clauses:
                cnf.append(cl + [g1[w]])
        if tmax:
            tv_ = pool.id(('tie', w)); tie[w] = tv_
            if a + 1 - c <= 0: continue
            if a + 1 - c > len(ls): cnf.append([tv_, g1[w]])
            else:
                for cl in CardEnc.atleast(ls, bound=a + 1 - c, vpool=pool, encoding=EncType.seqcounter).clauses:
                    cnf.append(cl + [tv_, g1[w]])
    for i, (d, p) in enumerate(nb):
        if d != dmin: continue
        c = 1 + (1 if (p is not None and nb[p][0] == dmin) else 0)
        need = a - c
        if need > 0:
            cnf.extend(atleast_of([-g1[w] for w in blocks[i]], need))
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
    st = dict(nF=nF, blocks=blocks, Rv=Rv, nb=nb, g1=g1, g2=g2, dmin=dmin, D1=D1, D2=D2, J=J, exF=exF, exu=exu,
              tight=tight, m0=m0, mmin=mmin, mmax=mmax)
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
    """per group a pair (c8, c7); sum c7 + 2 c8 = exF; m0 + sum c8 in [mmin, mmax]"""
    nb = st['nb']; blocks = st['blocks']; Rv = st['Rv']; J = st['J']; D1 = st['D1']; D2 = st['D2']
    dmin = st['dmin']; tight = st['tight']
    opts = []
    for B, (d, p) in zip(blocks, nb):
        o = []
        for c8 in range(0, len(B) + 1):
            for c7 in range(0, len(B) - c8 + 1):
                if tight and d == D2 and (c8 or c7): continue
                if tight and d == D1 and c8: continue
                if d == D1 and c7 > J - (1 if (p is not None and nb[p][0] == D1) else 0): continue
                o.append((c8, c7))
        opts.append(o)
    o = []
    for c8 in range(0, len(Rv) + 1):
        for c7 in range(0, len(Rv) - c8 + 1): o.append((c8, c7))
    opts.append(o)
    pidx = [i for i, (d, p) in enumerate(nb) if p is not None and p > i]
    sidx = [i for i, (d, p) in enumerate(nb) if p is None]
    out = []
    def rec(i, acc, ex, m8):
        if ex > st['exF'] or st['m0'] + m8 > st['mmax']: return
        if i == len(opts):
            if ex == st['exF'] and st['m0'] + m8 >= st['mmin']:
                vec = acc
                ok = True
                for k in pidx:
                    if nb[k][0] == nb[k + 1][0] and vec[k] < vec[k + 1]: ok = False
                for k, l in zip(pidx, pidx[1:]):
                    if (nb[k][0], nb[k + 1][0]) == (nb[l][0], nb[l + 1][0]) and (vec[k], vec[k + 1]) < (vec[l], vec[l + 1]): ok = False
                for k, l in zip(sidx, sidx[1:]):
                    if nb[k][0] == nb[l][0] and vec[k] < vec[l]: ok = False
                if ok: out.append(tuple(vec))
            return
        for (c8, c7) in opts[i]:
            rec(i + 1, acc + [(c8, c7)], ex + c7 + 2 * c8, m8 + c8)
    rec(0, [], 0, 0)
    return out


ST = {}

def cube_cls(vec):
    st = ST; E = st['E']; pool = IDPool(start_from=st['nv'] + 1)
    cls = []; nF = st['nF']
    allpairs = [(x, z) for x in range(nF) for z in range(x + 1, nF)]
    for gi, (grp, (c8, c7)) in enumerate(zip(st['blocks'] + [st['Rv']], vec)):
        lvl = [2] * c8 + [1] * c7 + [0] * (len(grp) - c8 - c7)
        for w, L in zip(grp, lvl):
            cls.append([st['g2'][w]] if L == 2 else [-st['g2'][w]])
            cls.append([st['g1'][w]] if L >= 1 else [-st['g1'][w]])
        for idx in range(len(grp) - 1):
            if lvl[idx] == lvl[idx + 1]:
                perm = list(range(nF)); x, z = grp[idx], grp[idx + 1]; perm[x] = z; perm[z] = x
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
        cmd = [SOLV + '/kissat', '-q', fn]
        if os.environ.get('PROOF'): cmd = [SOLV + '/kissat', '-q', '--no-binary', fn, fn[:-4] + '.drat']   # keep CNF + DRAT
        rr = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout); code = rr.returncode
    except subprocess.TimeoutExpired:
        code = -1
    if not os.environ.get('PROOF'): os.remove(fn)
    return {'cube': j, 'vec': [list(v) for v in vec], 'result': {10: 'SAT', 20: 'UNSAT'}.get(code, 'UNKNOWN'), 'time': round(time.time() - t0, 2)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('n', type=int); ap.add_argument('e', type=int); ap.add_argument('cfg', type=int); ap.add_argument('out')
    ap.add_argument('--J', type=int, default=4); ap.add_argument('--tmax', action='store_true')
    ap.add_argument('--mmin', type=int, default=1); ap.add_argument('--mmax', type=int, default=3)
    ap.add_argument('--jobs', type=int, default=2); ap.add_argument('--timeout', type=int, default=3600)
    ap.add_argument('--ids', default=None); ap.add_argument('--list', action='store_true')
    ap.add_argument('--done', default=None); ap.add_argument('--log', default=None)
    a = ap.parse_args()
    cfgs = configs(a.n, a.e)
    if a.cfg < 0:
        for i, c in enumerate(cfgs): print(i, c)
        return
    cfg = cfgs[a.cfg]
    os.makedirs(a.out, exist_ok=True)
    cnf, pool, E, st = build(a.n, a.e, cfg, a.J, a.tmax, a.mmin, a.mmax)
    base = os.path.join(a.out, f'D8_n{a.n}e{a.e}_c{a.cfg:02d}')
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
        futs = [ex.submit(solve, (j, v, base, a.timeout)) for j, v in jobs]
        for fu in as_completed(futs):
            r_ = fu.result(); r_.update(cfg=a.cfg, J=a.J, tmax=a.tmax, mmin=a.mmin, mmax=a.mmax)
            log.write(json.dumps(r_) + '\n'); log.flush()
            print(r_, flush=True)


if __name__ == '__main__':
    main()
