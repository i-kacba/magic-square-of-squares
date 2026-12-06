# Experiment 2, rational relaxation: three RATIONAL points P_-, P_0, P_+ on E_n with abscissae in arithmetic
# progression (the D-axis structure of a board without the requirement that the marks are doubles), in a
# lattice of rank two. Here the pairs (A), (B) are rational and g_n is computed exactly.
# Search: squarefree n <= NMAX with rank(E_n) = 2 (PARI ellrank, proved bounds), points a G1 + b G2 + T with
# |a|,|b| <= BOX, T torsion; all 3-term progressions among their abscissae (excluding x in {0, +-n}).
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from heights import hhat_X
from sage.all import EllipticCurve, QQ, ZZ, pari, matrix, gcd as sgcd

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 600
BOX = int(sys.argv[2]) if len(sys.argv) > 2 else 4


def strip(N, f):
    N = abs(N)
    while True:
        g = gcd(N, abs(f))
        if g == 1:
            return N
        N //= g


def B_of(x):
    d = int(QQ(x).denominator()); b = isqrt(d); assert b * b == d; return b


def gn(P, Q, n):
    if P.is_zero() or Q.is_zero():
        return None
    return strip(gcd(B_of(P[0]), B_of(Q[0])), 2 * n)


found = []
ncurves = 0
for n in range(5, NMAX + 1):
    if ZZ(n).squarefree_part() != n:
        continue
    E = EllipticCurve(QQ, [-n * n, 0])
    r = pari(E).ellrank()
    lo, hi, gens = int(r[0]), int(r[1]), r[3]
    if not (lo == hi == 2) or len(gens) < 2:
        continue
    G = E.saturation([E(list(g)) for g in gens])[0]
    G1, G2 = G[0], G[1]
    ncurves += 1
    tors = E.torsion_points()
    pts = {}
    for a in range(-BOX, BOX + 1):
        for b in range(-BOX, BOX + 1):
            for t in tors:
                P = a * G1 + b * G2 + t
                if P.is_zero() or P[0] in (0, n, -n):
                    continue
                pts.setdefault(P[0], (P, (a, b)))
    xs = list(pts)
    xset = set(xs)
    for i in range(len(xs)):
        for j in range(i + 1, len(xs)):
            mid = (xs[i] + xs[j]) / 2
            if mid in xset:
                (Pm, cm), (P0, c0), (Pp, cp) = pts[min(xs[i], xs[j])], pts[mid], pts[max(xs[i], xs[j])]
                found.append((n, Pm, P0, Pp, cm, c0, cp))
    print(f"n={n}: rank 2, {len(xs)} abscissae, progressions so far {len(found)}", flush=True)

print(f"\nsearched {ncurves} curves E_n (n <= {NMAX}, rank 2), box {BOX}: {len(found)} rational progressions")
RES = []
for (n, Pm, P0, Pp, cm, c0, cp) in found:
    E = Pm.curve()
    S = Pp[0] - P0[0]
    # relation from lattice coefficients (torsion ignored up to a factor 2: use 2*relation if needed)
    Mx = matrix(ZZ, [cm, c0, cp])
    minors = [Mx.matrix_from_rows([1, 2]).det(), -Mx.matrix_from_rows([0, 2]).det(), Mx.matrix_from_rows([0, 1]).det()]
    g = sgcd(minors)
    c = [int(v // g) for v in minors] if g else [0, 0, 0]
    if not any(c) or not (c[0] * Pm + c[1] * P0 + c[2] * Pp).is_zero():
        c = [2 * v for v in c]
    assert (c[0] * Pm + c[1] * P0 + c[2] * Pp).is_zero()
    rec = dict(n=n, xm=str(Pm[0]), x0=str(P0[0]), xp=str(Pp[0]), coeffs=(cm, c0, cp), c=c, nu=max(abs(v) for v in c),
               logn=lg(n), S=str(S))
    ph = []
    Ms = 1
    for em in (1, -1):
        for ep in (1, -1):
            C = c[1] + em * c[0] + ep * c[2]
            Tm, Tp = em * Pm - P0, ep * Pp - P0
            g_ = gn(Tm, Tp, n)
            hs = sum(hhat_X(Fr(int(QQ(T[0] / n).numerator()), int(QQ(T[0] / n).denominator()))) for T in (Tm, Tp) if not T.is_zero())
            ph.append(dict(eps=(em, ep), C=C, log_g=lg(g_) if g_ else 0.0, hsum=hs))
            if C:
                Ms = lcm(Ms, abs(C))
    rec['phases'] = ph
    rec['M'] = Ms
    rec['max_ratio_A'] = max((p['log_g'] / rec['logn']) for p in ph if p['C'] != 0) if any(p['C'] for p in ph) else None
    Bv = []
    for k in range(3):
        if c[k] == 0:
            continue
        i, j = [x for x in range(3) if x != k]
        PP = [Pm, P0, Pp]
        if Ms <= 60:
            g_ = gn(Ms * PP[i], Ms * PP[j], n)
            Bv.append(lg(g_) / rec['logn'] if g_ else 0.0)
    rec['max_ratio_B'] = max(Bv) if Bv else None
    RES.append(rec)
    print(f"n={n} x=({Pm[0]}, {P0[0]}, {Pp[0]}) coeffs {cm},{c0},{cp} relation c={c} nu={rec['nu']} "
          f"max log g/log n: (A) {rec['max_ratio_A']}, (B, M={Ms}) {rec['max_ratio_B']}")
json.dump(RES, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'out', 'exp2_rational.json'), 'w'), default=str)
