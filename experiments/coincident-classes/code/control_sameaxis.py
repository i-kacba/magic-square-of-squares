# Validation case: reproduce the coupling identity of squares/THEOREM.md (same-axis pairs) with this
# code base. Two progressions of the same class scaled to a common step D are placed as rows i<k;
# S = (M_k - M_i)/(k - i), m = M_i - i S. Checks at every prime:
#   odd p:  |n+ - n-| = 2 (v_p(S) - sum_j v_p(gcd(m + jD, S)))       (THEOREM.md, finite pairings)
#   p = 2:  |n+ - n-| = 2 v_2(S) - 4 + 2 v_2(i - k)
# and the generic local predictor pred_local of analyze.py.
# Usage: sage -python control_sameaxis.py RMAX
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import *
from itertools import combinations

def pred_local(XA, XB, p):
    tA, tB = max(0, -vpq(XA, p)), max(0, -vpq(XB, p))
    vd = vpq(XA - XB, p)
    if tA and tB: return 2 * (vd + tA) if tA == tB else 0
    if tA or tB: return 0
    kap2 = 0
    for a in (-1, 0, 1):
        va, vb = vpq(XA - a, p), vpq(XB - a, p)
        if va > 0 and vb > 0: kap2 = min(va, vb)
    return 2 * (vd - kap2)

R = int(sys.argv[1])
groups = {}
for r in range(2, R):
    for s in range(1, r):
        if (r - s) % 2 == 0 or gcd(r, s) != 1: continue
        n, u = sqfree(r * s * (r * r - s * s))
        groups.setdefault(n, []).append((r, s, u))
stats = dict(pairs=0, odd=0, oddfail=0, two=0, twofail=0, local=0, localfail=0)
for n, lst in groups.items():
    for (r1, s1, u1), (r2, s2, u2) in combinations(lst, 2):
        Lc = u1 * u2 // gcd(u1, u2); D = 4 * n * Lc * Lc
        mids = []
        for (r, s, k) in ((r1, s1, Lc // u1), (r2, s2, Lc // u2)):
            mids.append(k * (r * r + s * s))
        M1, M2 = sorted(b * b for b in mids)
        if M1 % 2 == 0 or M2 % 2 == 0 or gcd(M1, M2) != 1: continue   # board scope: all roots odd
        for (i, k) in ((-1, 0), (0, 1), (-1, 1)):
            if (M2 - M1) % (k - i): continue
            S = (M2 - M1) // (k - i); m = M1 - i * S
            if S <= 0 or gcd(gcd(m, S), D) != 1: continue
            # build marks directly (m need not be a square)
            def mark(ii):
                M = m + ii * S; y = isqrt(M - D) * isqrt(M) * isqrt(M + D)
                assert y * y == M * (M * M - D * D)
                nn, d = sqfree(D)
                return (F(M, D), F(y, nn * nn * d ** 3)), nn
            (A, nn), (B, _) = mark(i), mark(k)
            assert oncurve(A, nn) and oncurve(B, nn)
            ld = local_data(A, B, nn, set(factor(S)) | set(factor(D)))
            stats['pairs'] += 1
            g = [gcd(m + jj * D, S) for jj in (-1, 0, 1)]
            for p in set(factor(S)) | set(factor(D)) | set(ld['loc']):
                a, b = ld['loc'].get(p, (0, 0)); o = abs(a - b)
                if p == 2:
                    stats['two'] += 1; bad = (o != 2 * vp(S, 2) - 4 + 2 * vp(i - k, 2)); stats['twofail'] += bad
                    if bad and stats['twofail'] <= 8: print('DY', i, k, 'v2 S,D', vp(S,2), vp(D,2), 'n2', a, b, 'pred', 2*vp(S,2)-4+2*vp(i-k,2), 'local', pred_local(A[0],B[0],2))
                else:
                    stats['odd'] += 1; stats['oddfail'] += (o != 2 * (vp(S, p) - sum(vp(x, p) for x in g)))
                    stats['local'] += 1; stats['localfail'] += (o != pred_local(A[0], B[0], p))
print(stats)
