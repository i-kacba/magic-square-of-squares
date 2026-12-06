# Prime-by-prime test of candidate local identities for cross pairings <P_i,Q_j> (coincident classes),
# with the same-axis coupling identity of squares/THEOREM.md as control.
# Usage: sage -python analyze.py configs.txt out.jsonl [maxconfigs]
# configs.txt lines: n m S D i j ... (only m S D are used; all full rows/columns are found again).
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import *

def board_primes(cf, *extra):
    ps = set(factor(cf.D)) | set(factor(cf.S)) | set(factor(cf.S - cf.D)) | {2}
    for e in extra: ps |= set(factor(e))
    return ps

def pred_local(XA, XB, p):
    """Predicted |n+ - n-| at odd p for two doubles with abscissae XA != XB on n W^2 = X^3 - X
    (good reduction of Y^2 = X^3 - X over Q_p(sqrt n)):
      both poles of equal order t  -> 2 (v(XA-XB) + t);  poles of unequal order, or one pole -> 0;
      both integral                -> 2 (v(XA-XB) - 2 kappa), kappa = min(v(XA-a), v(XB-a))/2 if both
                                      reduce to the same 2-torsion point (a,0), a in {0,1,-1}; else 0."""
    tA, tB = max(0, -vpq(XA, p)), max(0, -vpq(XB, p))
    vd = vpq(XA - XB, p)
    if tA and tB:
        return 2 * (vd + tA) if tA == tB else 0
    if tA or tB:
        return 0
    kap2 = 0
    for a in (-1, 0, 1):
        va, vb = vpq(XA - a, p), vpq(XB - a, p)
        if va > 0 and vb > 0: kap2 = min(va, vb)
    return 2 * (vd - kap2)

def pred_cross_board(cf, i, j, p):
    """Board form for any (i,j): main term v_p(Delta_ij), Delta_ij = M_i S - N_j D = c_ij (S-D) + (i-j) D S,
    minus min(v_p D, v_p S) at shared primes, minus the 2-torsion coincidence term v_p(gcd(cell(i,-a), cell(-a,j)))
    elsewhere; zero at primes dividing exactly one step unless a row/column content absorbs the whole step."""
    m, S, D = cf.m, cf.S, cf.D
    Delta = (m + i * S) * S - (m + j * D) * D
    vD, vS = vp(D, p), vp(S, p)
    if vD and vS:
        return 2 * (vp(Delta, p) - min(vD, vS))
    if vD or vS:
        return 0
    kap2 = 0
    for a in (-1, 0, 1):
        c1, c2 = cell(m, S, D, i, -a), cell(m, S, D, -a, j)
        if c1 % p == 0 and c2 % p == 0:
            kap2 = min(vp(c1, p), vp(c2, p))
    return 2 * (vp(Delta, p) - kap2)

def Ki(i): return [k for k in (i - 1, i, i + 1) if k != 2 * i]

def pred_aligned(cf, i, p):
    """Board form for i=j: |n+ - n-| = 2 v_p(T / gcd(T, prod_{k in K_i}(m+kD))), T = (S-D)/gcd(S,D)."""
    m, S, D = cf.m, cf.S, cf.D
    T = (S - D) // gcd(S, D)
    prod = 1
    for k in Ki(i): prod *= (m + k * D)
    return 2 * (vp(T, p) - min(vp(T, p), vp(prod, p)))

def pred_sameaxis(cf, axis, i, k, p):
    """Coupling identity of THEOREM.md: odd p -> 2(v_p(S) - sum_j v_p(g'_j)) on the D-axis."""
    m, S, D = cf.m, cf.S, cf.D
    if axis == 'P':
        g = [gcd(m + jj * D, S) for jj in (-1, 0, 1)]; step = S
    else:
        g = [gcd(m + ii * S, D) for ii in (-1, 0, 1)]; step = D
    return 2 * (vp(step, p) - sum(vp(x, p) for x in g))

def main():
    inp, outp = sys.argv[1], sys.argv[2]
    maxc = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
    stats = {}
    def bump(k, ok):
        a = stats.setdefault(k, [0, 0]); a[0] += 1; a[1] += (0 if ok else 1)
    fails = []
    coinc = []
    edge = []
    with open(inp) as fh, open(outp, 'w') as out:
        for ln, line in enumerate(fh):
            if ln >= maxc: break
            t = line.split()
            m, S, D = int(t[1]), int(t[2]), int(t[3])
            cf = Config(m, S, D)
            if not cf.coincident: continue
            if gcd(gcd(m, S), D) != 1:
                continue   # keep the primitive normalisation of the theorem (gcd(m,S,D)=1)
            marks = cf.marks()
            pairs = []
            for i in cf.rows:
                for j in cf.cols: pairs.append(('X', i, j))
            for a in range(len(cf.rows)):
                for b in range(a + 1, len(cf.rows)): pairs.append(('P', cf.rows[a], cf.rows[b]))
            for a in range(len(cf.cols)):
                for b in range(a + 1, len(cf.cols)): pairs.append(('Q', cf.cols[a], cf.cols[b]))
            for kind, i, j in pairs:
                A = cf.P(i) if kind in 'XP' else cf.Q(i)
                Bm = cf.Q(j) if kind in 'XQ' else cf.P(j)
                assert oncurve(A, cf.n) and oncurve(Bm, cf.n)
                if A[0] == Bm[0]:
                    coinc.append((m, S, D, kind, i, j, cf.n, cf.positive, len(cf.sqcells)))
                    continue
                ld = local_data(A, Bm, cf.n, board_primes(cf))
                rec = dict(m=m, S=S, D=D, n=cf.n, kind=kind, i=i, j=j, pos=cf.positive,
                           sq=len(cf.sqcells), loc={}, Ainf=ld['Ainf'], xip=ld['xip'], xim=ld['xim'],
                           two_pair=pairing_from_local(ld))
                for p, (a, b) in ld['loc'].items():
                    rec['loc'][str(p)] = [a, b]
                oddsum = 0
                for p in set(ld['loc']) | board_primes(cf):
                    if p == 2: continue
                    a, b = ld['loc'].get(p, (0, 0)); o = abs(a - b); oddsum += o * log(p)
                    prl = pred_local(A[0], Bm[0], p)
                    okl = (prl == o); bump('local-' + kind, okl)
                    if not okl: fails.append(('local', kind, m, S, D, i, j, p, a, b, prl))
                    if kind == 'X':
                        pr = pred_cross_board(cf, i, j, p)
                        ok = (pr == o); bump('X-board', ok)
                        if not ok: edge.append(('X-board', m, S, D, i, j, p, a, b, pr))
                        if i == j:
                            pr2 = pred_aligned(cf, i, p)
                            ok2 = (pr2 == o); bump('X-aligned', ok2)
                            if not ok2: fails.append(('X-aligned', m, S, D, i, j, p, a, b, pr2))
                    else:
                        pr = pred_sameaxis(cf, kind, i, j, p)
                        ok = (pr == o); bump('same-axis', ok)
                        if not ok: fails.append(('same', kind, m, S, D, i, j, p, a, b, pr))
                a2, b2 = ld['loc'].get(2, (0, 0))
                rec['o2'] = abs(a2 - b2)
                rec['n2'] = [a2, b2]
                rec['v2'] = dict(D=vp(D, 2), S=vp(S, 2), SmD=vp(S - D, 2), m=vp(m, 2),
                                 XA=vpq(A[0], 2), XB=vpq(Bm[0], 2), delta=vpq(A[0] - Bm[0], 2))
                if kind == 'X' and m % 2 == 1 and S % 2 == 0 and D % 2 == 0:
                    Delta = (m + i * S) * S - (m + j * D) * D
                    t2 = vp(D, 2)
                    pr2 = 2 * (vp(Delta, 2) - t2 - 2) if vp(S, 2) == t2 else 0
                    okd = (pr2 == rec['o2']); bump('X-dyadic', okd)
                    if not okd: fails.append(('X-dyadic', m, S, D, i, j, a2, b2, pr2))
                rec['oddmass'] = oddsum / 4
                rec['L'] = 0.5 * log(m) if m > 0 else None
                hX_ = lambda X: max(logabs(F(X.numerator)), logabs(F(X.denominator)))
                rec['hA'] = hX_(A[0]) / 2 + xi(A[0]); rec['hB'] = hX_(Bm[0]) / 2 + xi(Bm[0])
                Delta = (m + i * S) * S - (m + j * D) * D if kind == 'X' else None
                if kind == 'X':
                    rec['logDelta'] = logabs(F(Delta))
                    rec['logSmD'] = logabs(F(S - D))
                    # exact finite mass sum_p |A_p| (all p) and the aligned main term K_x
                    rec['finmass'] = sum(0.25 * abs(a - b) * log(p) for p, (a, b) in ld['loc'].items())
                    if i == j:
                        T = (S - D) // gcd(S, D); pr_ = 1
                        for k in Ki(i): pr_ *= (m + k * D)
                        g_ = gcd(T, pr_)
                        rec['Kx'] = 0.5 * logabs(F(T, g_)) - (log(2) if T % 2 == 0 else 0.0)
                    u, v = A[0], Bm[0]
                    if u > 1 and v > 1:
                        rec['realcap'] = 0.5 * logabs(2 * (u + v) / abs(u - v))
                out.write(json.dumps(rec) + '\n')
    print(json.dumps(stats))
    for f in fails[:40]: print('FAIL', f)
    print('total fails', len(fails))
    print('board-form mismatches (content absorbs a whole step):', len(edge))
    for e in edge[:6]: print('EDGE', e)
    print('equal abscissae (A = +-B):', len(coinc))
    for c in coinc[:15]: print('COINC', c)

main()
