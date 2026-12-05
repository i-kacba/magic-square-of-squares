"""Frobenius on the rank-6 transcendental part of the K3 double plane of six lines over F_p.

T2  sign of the functional equation  ==  Legendre( prod of the 20 brackets ):  det of the local system is the
    quadratic character of prod [ijk], so the monodromy around each divisor [ijk] = 0 has determinant -1.
T3  association: traces of X_P and X_{P'} (P' = Gale dual) agree for Frobenius^k, k = 1, 2, 3.
T4  magic plane: characteristic polynomials at points of the magic plane (irreducibility, cyclotomic factors,
    evenness) -> generic Picard number 16 and no extra endomorphisms: the magic plane is not special.
"""
import random
import subprocess
import sys
from fractions import Fraction as Fr
from itertools import combinations
from lib import *

random.seed(20261202)


def counts(p, kmax, configs):
    """configs: list of six-point lists (points = line coefficient vectors). returns list of [N_1..N_kmax]."""
    inp = '\n'.join(' '.join(str(c % p) for v in P for c in v) for P in configs) + '\n'
    out = subprocess.run(['./k3count', str(p), str(kmax), '-'], input=inp, capture_output=True, text=True, check=True).stdout
    return [[int(t) for t in line.split()] for line in out.strip().split('\n')]


def general_position(P, p):
    return all(det3(P[i], P[j], P[k]) % p for i, j, k in combinations(range(6), 3))


def inv3(V, p):
    C = cof(V)
    d = sum(V[0][j] * C[0][j] for j in range(3)) % p
    di = pow(d, -1, p)
    return [[C[j][i] * di % p for j in range(3)] for i in range(3)]      # inverse = adj / det, adj = C^T


def charpoly(N, p):
    """N = [N1, N2, N3, N4] -> (coefficients e_1..e_6 of prod (t - alpha_i), sign eps)."""
    N1, N2, N3, N4 = N
    e1 = Fr(N1); e2 = Fr(N1 * N1 - N2, 2); e3 = Fr(N1 ** 3 - 3 * N1 * N2 + 2 * N3, 6)
    e4 = (e1 * N3 - e2 * N2 + e3 * N1 - N4) / 4
    eps = None
    for s in (1, -1):
        if e4 == s * p * p * e2 and (s == 1 or e3 == 0):
            eps = s if eps is None else 0        # 0 = undetermined (e2 = e4 = 0)
    if eps in (None, 0):
        return (e1, e2, e3, e4), eps
    return (e1, e2, e3, e4, eps * p ** 4 * e1, Fr(eps * p ** 6)), eps


def poly_from_e(e):
    """coefficients of t^6 - e1 t^5 + e2 t^4 - ... + e6 (highest first)."""
    return [Fr(1)] + [(-1) ** (i + 1) * e[i] for i in range(6)]


def test_T2_T3(p, ntrial):
    confs = []
    while len(confs) < ntrial:
        V = [[random.randrange(p) for _ in range(3)] for _ in range(3)]
        P = [[1, 0, 0], [0, 1, 0], [0, 0, 1]] + [[V[i][j] for i in range(3)] for j in range(3)]
        if not general_position(P, p):
            continue
        W = inv3(V, p)
        Vd = [[W[j][i] for j in range(3)] for i in range(3)]           # V^{-T}
        Pd = [[1, 0, 0], [0, 1, 0], [0, 0, 1]] + [[Vd[i][j] for i in range(3)] for j in range(3)]
        assert general_position(Pd, p)
        confs.append((P, Pd))
    res = counts(p, 4, [c for pair in confs for c in pair])
    sign_ok = sign_bad = undet = 0
    assoc_ok = assoc_bad = 0
    table = {}
    for idx, (P, Pd) in enumerate(confs):
        N, Nd = res[2 * idx], res[2 * idx + 1]
        if N[:3] == Nd[:3]:
            assoc_ok += 1
        else:
            assoc_bad += 1
        e, eps = charpoly(N, p)
        prod = 1
        for i, j, k in combinations(range(6), 3):
            prod = prod * det3(P[i], P[j], P[k]) % p
        if eps in (None, 0):
            undet += 1
            continue
        key = (eps, legendre(prod, p))
        table[key] = table.get(key, 0) + 1
    print(f'   p={p}: {ntrial} random general configurations')
    print(f'      association: traces of F, F^2, F^3 equal for P and P\': {assoc_ok} ok, {assoc_bad} different')
    print(f'      (sign of functional equation, Legendre(prod of 20 brackets)): count = {table}; undetermined {undet}')


def magic_points(p, how_many):
    """points (m,a,b) of the magic plane over F_p with all tropes and J nonzero and -J a square mod p,
    returned with the six points mod p (via the exact lift over Q(sqrt D) at an integer representative)."""
    out = []
    tries = 0
    while len(out) < how_many and tries < 5000:
        tries += 1
        mv, av, bv = random.randrange(1, p), random.randrange(p), random.randrange(p)
        A = lucas(mv, av, bv)
        if any(v % p == 0 for r in A for v in r) or (3 * mv) % p == 0:
            continue
        D = D_of(A)
        if D == 0 or D % p == 0 or legendre(D, p) != 1:
            continue
        if len({v % p for r in A for v in r}) < 9:
            continue
        K, V, lam = lift(A, +1)
        pts = six_points(V, K)
        loc = Local(K.D, p, 40, 0)
        sm = stable_model(pts, K, loc)
        if sm is None:
            continue
        P, vals = sm
        if any(v > 0 for v in vals.values()):
            continue
        out.append(((mv, av, bv), [[c % p for c in v] for v in P]))
    return out


def is_irreducible_mod(coeffs, l):
    """coeffs: integer polynomial, highest first; irreducibility over F_l by brute-force distinct-degree test."""
    n = len(coeffs) - 1
    f = [c % l for c in coeffs]
    def polymod(a):
        a = a[:]
        while len(a) >= len(f):
            c = a[0]
            if c:
                for i in range(len(f)):
                    a[i] = (a[i] - c * f[i]) % l
            a.pop(0)
        return a
    def mul(a, b):
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % l
        return polymod(r)
    def gcd_poly(a, b):
        a = a[:]; b = b[:]
        strip = lambda z: z[next((i for i, c in enumerate(z) if c), len(z)):]
        a, b = strip(a), strip(b)
        while b:
            inv = pow(b[0], -1, l)
            while len(a) >= len(b) and a:
                c = a[0] * inv % l
                for i in range(len(b)):
                    a[i] = (a[i] - c * b[i]) % l
                a = strip(a)
            a, b = b, a
        return a
    x = [1, 0]
    cur = polymod(x)
    for d in range(1, n // 2 + 1):
        # cur = x^(l^d) mod f
        e = l; base = cur; res = [1]
        while e:
            if e & 1:
                res = mul(res, base)
            base = mul(base, base); e >>= 1
        cur = res
        diff = [0] * (len(f) - 1 - len(cur)) + cur
        diff = diff[:]
        diff[-2] = (diff[-2] - 1) % l       # subtract x
        g = gcd_poly(f, diff)
        if len(g) > 1:
            return False
    return True


def test_T4(p, npts):
    pts = magic_points(p, npts)
    res = counts(p, 3, [P for _, P in pts])
    print(f'   p={p} (p mod 4 = {p % 4}): {len(pts)} points of the magic plane with D a nonzero square')
    for ((mv, av, bv), P), N in zip(pts, res):
        prod = 1
        for i, j, k in combinations(range(6), 3):
            prod = prod * det3(P[i], P[j], P[k]) % p
        eps = legendre(prod, p)                       # sign of the functional equation (test T2)
        N1, N2, N3 = N
        e1 = Fr(N1); e2 = Fr(N1 * N1 - N2, 2); e3 = Fr(N1 ** 3 - 3 * N1 * N2 + 2 * N3, 6)
        if eps == -1:
            assert e3 == 0, 'sign -1 requires e3 = 0'
        e = (e1, e2, e3, eps * p * p * e2, eps * p ** 4 * e1, Fr(eps * p ** 6))
        coeffs = poly_from_e(e)
        ints = all(c.denominator == 1 for c in coeffs)
        ci = [int(c) for c in coeffs]
        cyc = cyclotomic_degree(ci, p)
        irr = any(is_irreducible_mod(ci, l) for l in (11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113) if l != p)
        even = all(ci[i] == 0 for i in (1, 3, 5))
        print(f'      (m,a,b)={(mv, av, bv)} N1..N3={N} eps={eps} charpoly={ci} integral={ints} '
              f'cyclotomic degree={cyc} irreducible={irr} even={even}')


def cyclotomic_degree(ci, p):
    """degree of the part of P(t) whose roots are p * (root of unity); P monic degree 6 integer."""
    import cmath
    # numerical roots by Durand-Kerner
    n = 6
    roots = [complex(0.4, 0.9) ** i * p for i in range(n)]
    for _ in range(2000):
        new = []
        for i in range(n):
            num = sum(c * roots[i] ** (n - j) for j, c in enumerate(ci))
            den = 1
            for j in range(n):
                if j != i:
                    den *= (roots[i] - roots[j])
            new.append(roots[i] - num / den)
        roots = new
    deg = 0
    for r in roots:
        z = r / p
        if any(abs(z ** k - 1) < 1e-6 for k in (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 18)):
            deg += 1
    return deg


if __name__ == '__main__':
    which = sys.argv[1] if len(sys.argv) > 1 else 'all'
    if which in ('all', 'T23'):
        print('T2/T3: determinant character and association')
        for p, n in ((5, 60), (7, 120), (11, 60)):
            test_T2_T3(p, n)
    if which in ('all', 'T4'):
        print('T4: magic plane')
        for p, n in ((7, 6), (11, 8), (13, 8), (17, 8), (19, 8), (23, 6)):
            test_T4(p, n)
