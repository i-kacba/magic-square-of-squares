# Experiment 2: the common-divisor estimate G_board(kappa) of depth/PART2.md section 1.2-1.3, measured on
# the board pairs (A), (B) that genuine rational configurations supply.
#   (A)  (T_-^eps, T_+^eps), T_pm^eps = eps_pm P_pm - P_0, for sign pairs eps with C_eps != 0
#   (B)  ([M]P_i, [M]P_j), M = lcm of the nonzero |C_eps|, {i,j} = the two indices other than one k with c_k != 0
#   g_n(R,R') = prod_{p not | 2n} p^{min(v_p B(R), v_p B(R'))},  x(R) = a/B(R)^2 on the squarefree model E_n.
#   (G)  log g_n <= eps (h(R)+h(R')) + kappa log n + gamma(eps)    (heights in THEOREM.md normalisation)
# Part A validates g_n and the heights on the referee's counter-family (depth/PART2.md 1.1, member k=3).
# Part B: six-square deficient (two-support) configurations: E_4896 family and two-support families on fixed
#   and varying twists. Their third mark P_- is defined over K = Q(sqrt A(M_-)) only, so every (A) and (B)
#   pair contains a quadratic point (see REPORT 2). The common divisor is the degree-normalised one over K;
#   at the unit primes p | S (p not | 2 D y_0) it is computed exactly from rational data (formulas below) and
#   validated against a full computation in K on small members (exp2_validate.py).
import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from heights import hhat_X
from sage.all import EllipticCurve, QQ, ZZ, squarefree_part, factor

EPS_A = 1 / 160


def strip(N, f):
    N = abs(N)
    while True:
        g = gcd(N, abs(f))
        if g == 1:
            return N
        N //= g


def B_of(x):
    """B(R) for x(R) = a/B^2 in lowest terms (x rational)."""
    d = int(QQ(x).denominator())
    b = isqrt(d)
    assert b * b == d, d
    return b


def gn(x1, x2, n):
    g = gcd(B_of(x1), B_of(x2))
    return strip(g, 2 * n)


# ----------------------------------------------------------------- Part A: counter-family validation
print("== Part A: referee counter-family, validation of g_n and heights (depth/PART2.md table, k=3, 5)")
for (a, b) in ((167, 13), (664777, 330443)):
    t = QQ(a) / b
    F = (t * t + 8) * (t * t + 2) * (t * t - 4)
    Fp = ZZ(F.numerator() * F.denominator()).squarefree_part()
    w = (F / Fp).sqrt()
    pts = [(t * t + 2, 1), (-2 - 16 / t ** 2, 8 / t ** 3)]
    n = ZZ(6 * Fp).squarefree_part()
    k = (QQ(6 * Fp) / n).sqrt()
    E = EllipticCurve(QQ, [-n * n, 0])
    U = []
    for (x, z) in pts:
        X, Y = Fp * x, Fp ** 2 * w * z
        R = E(X / k ** 2, Y / k ** 3)
        U.append(2 * R)
    g = gn(U[0][0], U[1][0], n)
    hs = [hhat_X(Fr(int(QQ(P[0] / n).numerator()), int(QQ(P[0] / n).denominator()))) for P in U]
    hsage = [float(P.height()) / 2 for P in U]
    print(f"  t={t}: log n={lg(abs(n)):.2f}  h(U1)+h(U2)={sum(hs):.2f} (Sage/2: {sum(hsage):.2f})  log g_n={lg(g):.2f}  ratio={lg(g)/lg(abs(n)):.3f}")


# ----------------------------------------------------------------- Part B: degree-two board pairs
def roots_of_double(T, D):
    x, y = QQ(T[0]), QQ(T[1])
    a = abs((x * x - 2 * D * x - D * D) / (2 * y))
    b = abs((x * x + D * D) / (2 * y))
    c = abs((x * x + 2 * D * x - D * D) / (2 * y))
    assert b * b - a * a == D and c * c - b * b == D
    return tuple(Fr(int(v.numerator()), int(v.denominator())) for v in (a, b, c))


def pairs_two_support(tag, Ecur, T, a, b, n, extra):
    """marks P_0 = [a]R, P_+ = [b]R (R = 2T) on rows 0, +; third row reflected (quadratic mark)."""
    D0 = int(-Ecur.a4()) ** 0  # unused
    Dcur = isqrt(int(-Ecur.a4()))
    la, lb = roots_of_double(a * T, Dcur), roots_of_double(b * T, Dcur)
    m, S, D, rows = config_from_lines(la, 0, lb, 1)
    r0, r1 = rows[0], rows[1]
    y0, yp = r0[0] * r0[1] * r0[2], r1[0] * r1[1] * r1[2]
    assert y0 * y0 == m * (m * m - D * D) and yp * yp == (m + S) * ((m + S) ** 2 - D * D)
    # relation c_0 P_0 + c_+ P_+ = 0 with the positive ordinates chosen above
    E = EllipticCurve(QQ, [-D * D, 0])
    P0, Pp = E(m, y0), E(m + S, yp)
    if b * P0 == a * Pp:
        c0, cp = b, -a
    elif b * P0 == -a * Pp:
        c0, cp = b, a
    else:
        raise ValueError('relation not found')
    Cs = {(em, ep): c0 + ep * cp for em in (1, -1) for ep in (1, -1)}  # c_- = 0
    M = 1
    for v in Cs.values():
        if v:
            M = lcm(M, abs(v))
    Su = strip(strip(strip(S, 2), D), y0)
    Sp, Sm = gcd(Su, yp - y0), gcd(Su, -yp - y0)
    assert Sp * Sm == Su, (Sp, Sm, Su)
    X = lambda x: Fr(int(x), int(D))
    h0, hp, hm = hhat_X(X(m)), hhat_X(X(m + S)), hhat_X(X(m - S))
    out = dict(source=tag, n=int(n), a=a, b=b, nu=max(a, b), L=0.5 * lg(m), logn=lg(abs(n)),
               logSu=lg(Su), logS=lg(S), h0=h0, hp=hp, hm=hm, M=M, KS=0.5 * lg(KD_exact(m, D, S)),
               KD=0.5 * lg(KD_exact(m, S, D)))
    out.update(extra)
    phases = []
    for (em, ep), C in Cs.items():
        if C == 0:
            continue
        ell = Fr(ep * yp + y0, S)
        xT = ell * ell - (2 * m + S)
        hTp = hhat_X(Fr(xT.numerator, xT.denominator * D))
        hTm = hm + h0  # P_- is orthogonal to P_0 (Galois), h(eps P_- - P_0) = h(P_-) + h(P_0)
        lg_g = 0.5 * lg(Sp if ep == 1 else Sm)  # one of the two primes above each unit p (degree-normalised)
        phases.append(dict(eps=(em, ep), C=C, log_g=lg_g, hsum=hTp + hTm))
    out['phases'] = phases
    sum_g = sum(p['log_g'] for p in phases)
    sum_h = sum(p['hsum'] for p in phases)
    out['sum_log_g_A'] = sum_g
    out['kappa_A'] = (sum_g - EPS_A * sum_h) / (len(phases) * out['logn'])  # kappa needed by regime A
    out['theta_A_max'] = max(p['log_g'] / p['hsum'] for p in phases)
    out['kappa_phase_max'] = max((p['log_g'] - EPS_A * p['hsum']) / out['logn'] for p in phases)
    # (B): ([M]P_-, [M]P_0): both primes above every unit p, depth >= s_p  =>  log g >= log Su (normalised)
    out['log_g_B'] = lg(Su)
    out['hsum_B'] = M * M * (hm + h0)
    out['kappa_B'] = (lg(Su) - 1.1e-14 * out['hsum_B']) / out['logn']
    return out


RES = []
print("\n== Part B.1: E_4896 family (n = 34 fixed), P_0 = P, P_+ = [q]P")
d0 = 4896
E = EllipticCurve(QQ, [-d0 ** 2, 0])
P = E(145 ** 2, 127 * 145 * 161)
T = P.division_points(2)[0]
for q in range(2, 26):
    o = pairs_two_support('E4896', E, T, 1, q, 34, dict(q=q))
    RES.append(o)
    print(f"  q={q:2d} L={o['L']:8.2f} log S^u/2L={o['logSu']/(2*o['L']):.3f} sum_eps log g(A)={o['sum_log_g_A']:8.2f} "
          f"theta_max={o['theta_A_max']:.3f} kappa_A={o['kappa_A']:8.2f} kappa_phase_max={o['kappa_phase_max']:8.2f} "
          f"M={o['M']} kappa_B={o['kappa_B']:9.2f}", flush=True)

print("\n== Part B.2: two-support families on fixed twists (generator G, marks [a]2G, [b]2G)")
for n in (5, 6, 7, 14, 15, 34, 41):
    En = EllipticCurve(QQ, [-n * n, 0])
    G = En.gens()[0]
    for (a, b) in ((1, 2), (1, 3), (2, 3), (1, 5), (2, 5), (3, 5), (1, 7), (5, 7), (7, 9)):
        o = pairs_two_support('fixed n', En, G, a, b, n, {})
        RES.append(o)
    print(f"  n={n}: " + "  ".join(f"({o['a']},{o['b']}) kA={o['kappa_A']:.1f}" for o in RES if o['source'] == 'fixed n' and o['n'] == n), flush=True)

print("\n== Part B.3: two-support families with varying twist (x(T)/n = u, marks [a]2T, [b]2T)")
us = [QQ(p) / qq for p in range(2, 60) for qq in range(1, 40) if gcd(p, qq) == 1 and p != qq]
us = us[:: max(1, len(us) // 80)]
for (a, b) in ((1, 2), (1, 3), (2, 3), (1, 5), (2, 5), (3, 5)):
    row = []
    for u in us:
        f = u * (u * u - 1)
        n = ZZ(f.numerator() * f.denominator()).squarefree_part()
        if abs(n) == 1:
            continue
        En = EllipticCurve(QQ, [-n * n, 0])
        y2 = QQ(n) ** 3 * f
        T0 = En(n * u, y2.sqrt())
        o = pairs_two_support('varying n', En, T0, a, b, abs(n), dict(u=str(u)))
        RES.append(o)
        row.append(o)
    ks = sorted(o['kappa_A'] for o in row)
    kp = sorted(o['kappa_phase_max'] for o in row)
    print(f"  (a,b)=({a},{b}): N={len(row)} kappa_A min/median/max = {ks[0]:.3f}/{ks[len(ks)//2]:.3f}/{ks[-1]:.3f}; "
          f"per-phase max min/median = {kp[0]:.3f}/{kp[len(kp)//2]:.3f}; logn/L median {sorted(o['logn']/o['L'] for o in row)[len(row)//2]:.3f}", flush=True)

json.dump(RES, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'out', 'exp2.json'), 'w'), default=str)
