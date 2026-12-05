"""Local (p-adic) structure of the six-line configuration of a semi-magic / magic square.

For a square A and a prime p >= 5 that splits in k = Q(sqrt D) (D = -J), take the two embeddings k -> Q_p,
put the six points into a model that is GIT-stable modulo p (distinct points, no four collinear) and read
off the valuations of the 20 brackets.  A vanishing bracket = three concurrent lines = a D4 point of the
double sextic; the K3 is unramified there iff that valuation is even.

Part A: all semi-magic squares of squares with S <= Smax (rational objects).
Part B: p-adic points of the magic plane (m,a,b) in the positions that matter:
        p | m only;  p | m, a (complete quadrangle);  p | m, a-b (cusp);  p | entry;  p | entry and J.
"""
import sys
from itertools import combinations
from lib import *


def search(Smax):
    found = []
    for S in range(3, Smax + 1):
        trip = [(x, y, z) for x in range(1, isqrt(S) + 1) for y in range(1, isqrt(S - x * x) + 1)
                for z in [isqrt(S - x * x - y * y)] if z >= 1 and x * x + y * y + z * z == S]
        if len(trip) < 3:
            continue
        for r1, r2 in combinations(trip, 2):
            r3 = []
            for j in range(3):
                t = S - r1[j] ** 2 - r2[j] ** 2
                if t <= 0 or isqrt(t) ** 2 != t:
                    break
                r3.append(isqrt(t))
            else:
                X = [list(r1), list(r2), r3]
                flat = [v for row in X for v in row]
                if len(set(flat)) == 9 and gcd(*flat) == 1 and tuple(r3) > r2:
                    found.append((S, X))
    return found


def cell_of_triple(t):
    """triple (any of the 20) -> ('S',) or (l,k) cell whose split contains it."""
    t = tuple(sorted(t)); comp = tuple(sorted(set(range(6)) - set(t)))
    if t == (0, 1, 2) or comp == (0, 1, 2):
        return 'S'
    for l in range(3):
        for k in range(3):
            s = split_of_cell(l, k)
            if s == t or s == comp:
                return (l, k)


def local_report(A, p, N=120):
    """returns list over the two primes above p: dict cell -> list of (triple, valuation) or None (no stable model)."""
    out = []
    K, V, lam = lift(A, +1)
    pts = six_points(V, K)
    for which in (0, 1):
        loc = Local(K.D, p, N, which)
        sm = stable_model(pts, K, loc)
        if sm is None:
            out.append(None); continue
        P, vals = sm
        rep = {}
        for t, v in vals.items():
            if v > 0:
                rep.setdefault(cell_of_triple(t), []).append((t, v))
        out.append((rep, trace_six_lines(P, p) if p < 400 else None))
    return out


def partA(Smax):
    sq = [(S, X) for S, X in search(Smax)]
    print(f'Part A: {len(sq)} primitive semi-magic squares of squares, S <= {Smax}')
    stat = {'single_ok': 0, 'single_bad': 0, 'S_ok': 0, 'S_bad': 0, 'tang': 0, 'tang_pred_ok': 0, 'tang_pred_bad': 0,
            'nostable': 0, 'multi': 0, 'multi_ok': 0, 'multi_bad': 0, 'inert_or_ram_skipped': 0, 'squares': 0}
    shown = 0
    examples_tang = []
    for S, X in sq:
        A = [[v * v for v in r] for r in X]
        D = D_of(A)
        if D == 0:
            continue
        stat['squares'] += 1
        primes = set(factor(S))
        for r in X:
            for v in r:
                primes |= set(factor(v))
        for p in sorted(primes):
            if p < 5 or p > 3000:
                continue
            e2 = vp(D, p)
            if e2 % 2 or legendre(D // p ** e2, p) != 1:
                stat['inert_or_ram_skipped'] += 1
                continue
            rep = local_report(A, p)
            cells = [(l, k) for l in range(3) for k in range(3) if X[l][k] % p == 0]
            pS = S % p == 0
            if any(r is None for r in rep):
                stat['nostable'] += 1
                print('   NO STABLE MODEL', S, X, p, 'cells', cells, 'p|S', pS, 'v_p(D)', e2)
                continue
            if e2 == 0:
                # each vanishing trope: exactly one bracket at each prime, valuation = v_p(trope); the two primes give
                # complementary triples
                ok = True
                for which in (0, 1):
                    r = rep[which][0]
                    expect = {c: 2 * vp(X[c[0]][c[1]], p) for c in cells}
                    if pS:
                        expect['S'] = vp(S, p)
                    got = {c: lst for c, lst in r.items()}
                    if set(got) != set(expect) or any(len(l) != 1 or l[0][1] != expect[c] for c, l in got.items()):
                        ok = False
                r0, r1 = rep[0][0], rep[1][0]
                for c in r0:
                    if c in r1 and ok:
                        t0 = set(r0[c][0][0]); t1 = set(r1[c][0][0])
                        if t0 | t1 != set(range(6)):
                            ok = False
                key = 'multi' if len(cells) + pS > 1 else ('S' if pS else 'single')
                if key == 'multi':
                    stat['multi'] += 1
                stat[key + ('_ok' if ok else '_bad')] += 1
                if not ok:
                    print('   MISMATCH', S, X, p, rep)
            else:
                # p | D: tangency.  prediction for a single cell c with n = v_p(x_c), q = R1^2 - R2^2
                stat['tang'] += 1
                if len(cells) == 1 and not pS:
                    l, k = cells[0]
                    rr = [i for i in range(3) if i != l]; cc = [j for j in range(3) if j != k]
                    R1 = X[rr[0]][cc[0]] * X[rr[1]][cc[1]]; R2 = X[rr[0]][cc[1]] * X[rr[1]][cc[0]]
                    n = vp(X[l][k], p); vq = vp(R1 * R1 - R2 * R2, p)
                    pred = tuple(sorted((2 * n - vq, vq))) if vq < n else (n, n)
                    got = []
                    for which in (0, 1):
                        lst = rep[which][0].get((l, k), [])
                        got.append(tuple(sorted(v for _, v in lst)))
                    okp = all(g == pred or (vq == n) for g in got) and all(set(r[0]) <= {(l, k)} for r in rep)
                    stat['tang_pred_ok' if okp else 'tang_pred_bad'] += 1
                    if len(examples_tang) < 12 or not okp:
                        examples_tang.append((S, X, p, n, vq, e2, pred, got, okp))
    print('   statistics:', stat)
    print('   tangency examples (S, X, p, v_p(x_c), v_p(q_c), v_p(D), predicted (alpha,beta), observed at the two primes, ok):')
    for ex in examples_tang[:16]:
        print('    ', ex)


def partB():
    print('Part B: p-adic points of the magic plane (entries need not be global squares)')
    cases = []
    for p in (5, 7, 11, 13, 29, 37):
        cases += [
            ('p | m only', p, (p * p, 2, 5) if p != 7 else (p * p, 3, 5)),
            ('p | m, a   (0:0:1)', p, (p * p * 3, p * p * 2, 1)),
            ('p | m, b   (0:1:0)', p, (p * p * 3, 1, p * p * 2)),
            ('p | m, a-b (0:1:1) cusp', p, (p * p * 3, 1 + p * p, 1)),
            ('p | m, a+b (0:1:-1) cusp', p, (p * p * 3, 1 + p * p, -1)),
            ('p | m+a only', p, (1, p * p - 1, 3 if p != 5 else 7)),
            ('p | m+a+b only', p, (1, p * p - 4, 3)),
            ('p | m+a, m-a-b (two entries)', p, (1, p * p - 1, 2 + p * p)),
        ]
    for name, p, (mv, av, bv) in cases:
        A = lucas(mv, av, bv)
        D = D_of(A)
        e2 = vp(D, p)
        if D == 0 or e2 % 2 or legendre(D // p ** e2, p) != 1:
            print(f'   {name:30s} p={p} (m,a,b)={(mv, av, bv)}: v_p(D)={e2}, not split -> skipped')
            continue
        K, V, lam = lift(A, +1)
        pts = six_points(V, K)
        res = []
        for which in (0, 1):
            loc = Local(K.D, p, 160, which)
            sm = stable_model(pts, K, loc)
            if sm is None:
                res.append('NO STABLE MODEL')
            else:
                P, vals = sm
                res.append(sorted((''.join(str(i + 1) for i in t), v) for t, v in vals.items() if v > 0))
        tro = {('S' if i < 0 else (i // 3, i % 3)): vp(x, p) for i, x in [(-1, 3 * mv)] + list(enumerate(v for r in A for v in r)) if x % p == 0}
        print(f'   {name:30s} p={p} (m,a,b)={(mv, av, bv)}: v_p(D)={e2}; v_p(tropes)={tro}')
        print(f'        brackets with positive valuation at the two primes: {res[0]} | {res[1]}')


if __name__ == '__main__':
    Smax = int(sys.argv[1]) if len(sys.argv) > 1 else 6000
    partB()
    partA(Smax)
