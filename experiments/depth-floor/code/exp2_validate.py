# Validation of the degree-two common-divisor formula used in exp2.py, by a full computation in
# K = Q(sqrt A(M_-)) on small two-support six-square configurations (rows 0, + full; row - quadratic).
# Claims checked, for every unit prime p | S (p not | 2 D y_0), with s = v_p(S):
#   (1) p splits in K;
#   (2) for each eps_-: T_-^eps = eps_- P_- - P_0 has depth >= s at exactly one prime above p;
#   (3) T_+^eps has depth exactly s iff eps_+ y_+ = y_0 mod p (else 0);
#   (4) [M]P_- has depth >= s at both primes above p, [M]P_0 depth >= s;
# and the full degree-normalised log g over K on the squarefree model E_n (all primes not | 2n) is compared
# with the unit-prime value 1/2 log S^u_{eps_+} used in exp2.py.
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from sage.all import EllipticCurve, QQ, ZZ, NumberField, PolynomialRing, factor, lcm as slcm
from math import log as mlog


def roots_of_double(T, D):
    x, y = QQ(T[0]), QQ(T[1])
    a = abs((x * x - 2 * D * x - D * D) / (2 * y)); b = abs((x * x + D * D) / (2 * y)); c = abs((x * x + 2 * D * x - D * D) / (2 * y))
    return tuple(Fr(int(v.numerator()), int(v.denominator())) for v in (a, b, c))


def strip(N, f):
    N = abs(N)
    while True:
        g = gcd(N, abs(f))
        if g == 1:
            return N
        N //= g


def run(n, a, b, Tgen=None):
    En = EllipticCurve(QQ, [-n * n, 0])
    T = Tgen if Tgen is not None else En.gens()[0]
    la, lb = roots_of_double(a * T, n), roots_of_double(b * T, n)
    m, S, D, rows = config_from_lines(la, 0, lb, 1)
    r0, r1 = rows[0], rows[1]
    y0, yp = r0[0] * r0[1] * r0[2], r1[0] * r1[1] * r1[2]
    Am = (m - S) * ((m - S) ** 2 - D * D)
    d = ZZ(Am).squarefree_part()
    k2 = QQ(D) / n
    k = k2.sqrt()
    assert k in QQ
    R = PolynomialRing(QQ, 'z'); z = R.gen()
    K = NumberField(z * z - d, 'w'); w = K.gen()
    ym = (QQ(Am) / d).sqrt() * w
    EK = EllipticCurve(K, [-D * D, 0])
    P0, Pp, Pm = EK(m, y0), EK(m + S, yp), EK(m - S, ym)
    if b * P0 == a * Pp:
        c0, cp = b, -a
    else:
        assert b * P0 == -a * Pp
        c0, cp = b, a
    Cs = {(em, ep): c0 + ep * cp for em in (1, -1) for ep in (1, -1)}
    M = 1
    for v in Cs.values():
        M = lcm(M, abs(v))
    Su = strip(strip(strip(S, 2), D), y0)
    fac = factor(ZZ(Su))
    ok = True
    dep = lambda Q, P: max(0, -Q[0].valuation(P)) // 2 if Q != EK(0) else 10 ** 9
    MPm, MP0 = M * Pm, M * P0
    for p, s in fac:
        Ps = K.primes_above(p)
        if len(Ps) != 2:
            ok = False; print('   not split:', p); continue
        for em in (1, -1):
            Tm = em * Pm - P0
            ds = [dep(Tm, P) for P in Ps]
            if sorted(x >= s for x in ds) != [False, True]:
                ok = False; print('   claim 2 fails at', p, ds, s)
        for ep in (1, -1):
            Tp = ep * Pp - P0
            dd = dep(Tp, Ps[0])
            aligned = (ep * yp - y0) % p == 0
            if (dd == s) != aligned or (not aligned and dd != 0):
                ok = False; print('   claim 3 fails at', p, dd, s, aligned)
        if not all(dep(MPm, P) >= s and dep(MP0, P) >= s for P in Ps):
            ok = False; print('   claim 4 fails at', p)
    # full degree-normalised common divisor on E_n (x_n = x_D / k^2), all primes not dividing 2n
    full = {}
    for (em, ep), C in Cs.items():
        if C == 0:
            continue
        Tm, Tp = em * Pm - P0, ep * Pp - P0
        xm, xp = Tm[0] / k2, Tp[0] / k2
        tot = 0.0
        for P, e in K.ideal(xm).denominator().factor():
            if (2 * n) % P.smallest_integer() == 0:
                continue
            dm_ = e // 2
            dp_ = max(0, -xp.valuation(P)) // 2
            tot += min(dm_, dp_) * mlog(P.norm())
        full[(em, ep)] = tot / 2
    pred = {(em, ep): 0.5 * lg(gcd(Su, ep * yp - y0)) for (em, ep) in Cs}
    print(f"n={n} (a,b)=({a},{b}): digits(m)={len(str(m))}, disc class d={d}, unit primes {len(fac)}, claims 1-4 {'hold' if ok else 'FAIL'}")
    for kk in full:
        print(f"   eps={kk}: full log g over K (normalised) = {full[kk]:.4f}; unit-prime formula = {pred[kk]:.4f}; excess {full[kk]-pred[kk]:.4f}")
    return ok


for (n, a, b) in ((6, 1, 2), (5, 1, 2), (7, 1, 2), (6, 1, 3), (14, 1, 2), (15, 1, 2)):
    try:
        run(n, a, b)
    except Exception as ex:
        print('error', n, a, b, ex)
