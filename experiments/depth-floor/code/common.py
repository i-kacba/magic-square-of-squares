# Shared exact helpers for the depth and common-divisor experiments.
# Conventions of effective-heights-lean squares/THEOREM.md: cells m + i*S + j*D, i,j in {-1,0,1};
# D-lines (rows) have fixed i, middles M_i = m + i*S; S-lines (columns) have fixed j, middles N_j = m + j*D.
# K_D = (1/2) log(D / prod_p p^{max_i min(v_p(M_i), v_p(D))}) = common pole depth of the three normalised
# abscissae M_i/D (THEOREM.md section 2: "the sum of their pointwise minima over the three marks is K_D").
# For a primitive board the g_i = gcd(M_i, D) are pairwise coprime and this is (1/2) log(D/(g_- g_0 g_+)).
# Everything here is exact integer arithmetic; logs are taken only at the end.
from math import gcd, isqrt, log
from fractions import Fraction as Fr


def lcm(a, b):
    return a // gcd(a, b) * b


def issq(n):
    return n >= 0 and isqrt(n) ** 2 == n


def lg(n):
    """natural log of a positive integer of any size."""
    n = abs(int(n))
    b = n.bit_length()
    if b < 1000:
        return log(n)
    sh = b - 900
    return log(n >> sh) + sh * log(2)


def content_lcm(D, mids):
    L = 1
    for M in mids:
        L = lcm(L, gcd(M, D))
    return L


def KD_exact(m, S, D):
    """returns q = D / lcm_i gcd(M_i, D), so that K_D = (1/2) log q."""
    D, S = abs(D), abs(S)
    c = content_lcm(D, [m - S, m, m + S])
    assert D % c == 0
    return D // c


def cells(m, S, D):
    return {(i, j): m + i * S + j * D for i in (-1, 0, 1) for j in (-1, 0, 1)}


def full_lines(m, S, D):
    c = cells(m, S, D)
    rows = [i for i in (-1, 0, 1) if all(issq(c[(i, j)]) for j in (-1, 0, 1))]
    cols = [j for j in (-1, 0, 1) if all(issq(c[(i, j)]) for i in (-1, 0, 1))]
    nsq = sum(issq(v) for v in c.values())
    return rows, cols, nsq


def board_shaped(m, S, D):
    """all nine cells positive and distinct."""
    return m > abs(S) + abs(D) and abs(S) != abs(D) and S != 0 and D != 0


def config_from_lines(l1, i1, l2, i2):
    """l1, l2: rational root triples (a,b,c) with b^2-a^2 = c^2-b^2 (the SAME difference D after the
    caller's scaling); i1 != i2 in {-1,0,1} are their row labels. Returns the integral configuration
    (m, S, D) whose rows i1, i2 are the squares of the given roots, scaled so that the six roots are
    coprime integers (and m integral: if needed the roots are doubled once)."""
    l1 = [Fr(x) for x in l1]
    l2 = [Fr(x) for x in l2]
    D1 = l1[1] ** 2 - l1[0] ** 2
    assert D1 == l1[2] ** 2 - l1[1] ** 2 == l2[1] ** 2 - l2[0] ** 2 == l2[2] ** 2 - l2[1] ** 2
    den = 1
    for x in l1 + l2:
        den = lcm(den, x.denominator)
    r1 = [abs(int(x * den)) for x in l1]
    r2 = [abs(int(x * den)) for x in l2]
    g = 0
    for x in r1 + r2:
        g = gcd(g, x)
    r1 = [x // g for x in r1]
    r2 = [x // g for x in r2]
    for scale in (1, 2):
        M1, M2 = (scale * r1[1]) ** 2, (scale * r2[1]) ** 2
        D = (scale * r1[1]) ** 2 - (scale * r1[0]) ** 2
        if (M2 - M1) % (i2 - i1) == 0:
            S = (M2 - M1) // (i2 - i1)
            m = M1 - i1 * S
            if (m - M1) % 1 == 0:
                break
    rows = {i1: [scale * x for x in r1], i2: [scale * x for x in r2]}
    return m, S, D, rows


def describe(m, S, D, extra=None):
    """K_D, K_S, L for an integral configuration; reflect so that S, D > 0 (K is invariant)."""
    q = KD_exact(m, S, D)
    qs = KD_exact(m, D, S)
    L = 0.5 * lg(m) if m > 0 else float('nan')
    kd = 0.5 * lg(q)
    ks = 0.5 * lg(qs)
    rows, cols, nsq = full_lines(m, S, D) if max(abs(m), abs(S), abs(D)).bit_length() < 4000 else (None, None, None)
    d = dict(KD=kd, KS=ks, L=L, KD_L=kd / L, KS_L=ks / L, qD=q, qS=qs, rows=rows, cols=cols, nsq=nsq,
             board_shaped=board_shaped(m, S, D), digits=len(str(abs(m))))
    if extra:
        d.update(extra)
    return d
