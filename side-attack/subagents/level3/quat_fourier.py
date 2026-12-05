"""(1) Hurwitz-quaternion parametrisation of magic lines x^2+y^2+z^2 = 3e^2:
        v(alpha) = alpha (i+j+k) conj(alpha),  N(alpha) = e.
    Check: every primitive integer point of the sphere is hit, each by
    exactly 6 Hurwitz alpha (right Z[omega]^x, omega=(-1+i+j+k)/2).
(2) 12-line identity sigma_L^2 + 2 N(w_L) = 9 r_L^2 and the Fourier /
    autocorrelation description, on both controls.
(3) K-control: Phi_K(xyw) = prod_{P not | 6} (3, xyw)_P for its 8
    progression lines (K = Q(sqrt17, sqrt321), totally real).
"""
import itertools
import math
from collections import Counter

import numpy as np

import grids as G


def qmul(a, b):
    a0, a1, a2, a3 = a
    b0, b1, b2, b3 = b
    return (a0*b0 - a1*b1 - a2*b2 - a3*b3,
            a0*b1 + a1*b0 + a2*b3 - a3*b2,
            a0*b2 - a1*b3 + a2*b0 + a3*b1,
            a0*b3 + a1*b2 - a2*b1 + a3*b0)


def conj(a):
    return (a[0], -a[1], -a[2], -a[3])


def hurwitz_of_norm(e):
    """Hurwitz quaternions of norm e, in doubled coordinates (all even or all
    odd), returned as 4-tuples of halves*2."""
    out = []
    lim = 2 * math.isqrt(e) + 2
    for t in itertools.product(range(-lim, lim + 1), repeat=3):
        s = 4 * e - sum(c * c for c in t)
        if s < 0:
            continue
        r = math.isqrt(s)
        if r * r != s:
            continue
        for t0 in {r, -r}:
            q = (t0,) + t
            if len({c % 2 for c in q}) == 1:
                out.append(q)
    return out


def check_quaternions(emax):
    u = (0, 2, 2, 2)                       # 2(i+j+k) in doubled coords
    for e in range(1, emax + 1, 2):
        if e % 3 == 0:
            continue
        hits = Counter()
        for a in hurwitz_of_norm(e):
            v = qmul(qmul(a, u), conj(a))  # = 8 * alpha(i+j+k)conj(alpha)
            assert v[0] == 0 and all(c % 8 == 0 for c in v[1:])
            vec = tuple(c // 8 for c in v[1:])
            hits[vec] += 1
        R = 3 * e * e
        prim = set()
        m = math.isqrt(R)
        for x in range(-m, m + 1):
            for y in range(-m, m + 1):
                z2 = R - x * x - y * y
                if z2 < 0:
                    continue
                z = math.isqrt(z2)
                if z * z != z2:
                    continue
                for zz in {z, -z}:
                    if math.gcd(math.gcd(x, y), zz) == 1:
                        prim.add((x, y, zz))
        prim_hits = {v: n for v, n in hits.items() if math.gcd(math.gcd(*v[:2]), v[2]) == 1}
        both = set(prim_hits) | {tuple(-c for c in v) for v in prim_hits}
        ok = both == prim and not (set(prim_hits) & {tuple(-c for c in v) for v in prim_hits}) and set(prim_hits.values()) <= {6}
        print(f"  e={e:3d}: primitive sphere points {len(prim):5d}, hit by alpha: "
              f"{len(prim_hits):5d}, fibre sizes {sorted(set(prim_hits.values()))} "
              f"{'OK: prim = +-image, disjoint' if ok else 'MISMATCH'}")


# ---------------- Fourier / 12-line identity ----------------

OMEGA = np.exp(2j * np.pi / 3)


def all_lines():
    """12 affine lines of F_3^2 as ordered triples p, p+d, p+2d (balanced reps)."""
    def red(v):
        return tuple(((c + 1) % 3) - 1 for c in v)
    lines = set()
    out = []
    for d in ((1, 0), (0, 1), (1, 1), (1, -1)):
        for p in G.CELLS:
            L = tuple(red((p[0] + t * d[0], p[1] + t * d[1])) for t in range(3))
            key = frozenset(L)
            if key not in lines:
                lines.add(key)
                out.append(L)
    return out


def line_identity(roots, r_of):
    worst = 0.0
    for L in all_lines():
        x, y, z = (roots[c] for c in L)
        s = x + y + z
        w = x + y * OMEGA + z * OMEGA ** 2
        lhs = s * s + 2 * abs(w) ** 2
        rhs = 9 * r_of(L) ** 2
        worst = max(worst, abs(lhs - rhs) / rhs)
    return worst


def fourier_check(roots, m, a, b):
    X = {k: sum(roots[c] * OMEGA ** (-(k[0] * c[0] + k[1] * c[1])) for c in G.CELLS)
         for k in G.CELLS}
    S = {k: sum(X[h] * X[((k[0] - h[0] + 1) % 3 - 1, (k[1] - h[1] + 1) % 3 - 1)]
                for h in G.CELLS) / 9 for k in G.CELLS}
    expect = {k: 0 for k in G.CELLS}
    expect[(0, 0)] = 9 * m
    expect[(1, 0)] = 3 * a * (OMEGA ** -1 - OMEGA)
    expect[(-1, 0)] = 3 * a * (OMEGA - OMEGA ** -1)
    expect[(0, 1)] = 3 * b * (OMEGA ** -1 - OMEGA)
    expect[(0, -1)] = 3 * b * (OMEGA - OMEGA ** -1)
    return max(abs(S[k] - expect[k]) for k in G.CELLS) / m


def controls():
    K = {"E": 425, "Ea": 529, "W": 321, "N": 729, "S": 121, "A": 833, "C": 17,
         "D": 225, "B": 625}
    m, a, b = 425, 104, 304
    inv = {v: k for k, v in G.NAME.items()}
    rootsK = {inv[n]: math.sqrt(v) for n, v in K.items()}
    assert all(abs(rootsK[c] ** 2 - G.grid(m, a, b)[c]) < 1e-9 for c in G.CELLS)

    def r_of(L):
        if _is_progression(L) or len({c[0] for c in L}) < 3 or len({c[1] for c in L}) < 3:
            return rootsK[_middle(L)] if _is_progression(L) else rootsK[(0, 0)]
        return rootsK[(0, 0)]
    print("  K-control: 12-line identity rel. error",
          line_identity(rootsK, r_of),
          "; Fourier/autocorrelation rel. error", fourier_check(rootsK, m, a, b))


def _is_progression(L):
    # rows, columns and the four central lines; broken diagonals are magic only
    return any(all(c[k] == L[0][k] for c in L) for k in (0, 1)) or (0, 0) in L


def _middle(L):
    # middle cell of a progression line = the one equal to the mean in Z^2
    for c in L:
        others = [o for o in L if o != c]
        if (others[0][0] + others[1][0], others[0][1] + others[1][1]) == (2 * c[0], 2 * c[1]):
            return c
    raise ValueError(L)


def _middle_is(L, k):
    return _middle(L) == L[k]


# ---------------- K-control Hilbert symbols ----------------

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def residue_degree_one(p):
    if p == 17:
        return legendre(321, 17) == 1
    if p == 107:
        return legendre(17, 107) == 1
    return legendre(17, p) == 1 and legendre(321, p) == 1


def phi_K(q, D):
    """prod over primes P of K not over 6 of (3, q*sqrt(D))_P, K totally real."""
    N = q ** 4 * (D * D if D != 1 else 1)
    val = 1
    n = N
    p = 2
    fac = Counter()
    while p * p <= n:
        while n % p == 0:
            fac[p] += 1
            n //= p
        p += 1
    if n > 1:
        fac[n] += 1
    for p, k in fac.items():
        if p in (2, 3) or not residue_degree_one(p):
            continue
        val *= legendre(3, p) ** k
    return val


def k_control_symbols():
    rt = {"E": (5, 17), "Ea": (23, 1), "W": (1, 321), "N": (27, 1), "S": (11, 1),
          "A": (7, 17), "C": (1, 17), "D": (15, 1), "B": (25, 1)}
    for L in G.prog_lines():
        names = [G.NAME[c] for c in L]
        q, d = 1, 1
        for n in names:
            q *= rt[n][0]
            d *= rt[n][1]
        s = 1
        for p in (17, 321):
            while d % (p * p) == 0:
                d //= p * p
                s *= p
        print(f"  line {names}: xyw = {q * s}*sqrt({d}); Phi_K = {phi_K(q * s, d)}")
    print(f"  centre e = 5*sqrt(17): Phi_K = {phi_K(5, 17)}")


if __name__ == "__main__":
    print("(1) Hurwitz parametrisation of magic lines")
    check_quaternions(61)
    print("(2) 12-line identity and Fourier description")
    controls()
    m, a, b = 425 ** 2, 373 ** 2 - 425 ** 2, 565 ** 2 - 425 ** 2
    g = G.grid(m, a, b)
    print("  Bremner (real roots, 2 irrational): Fourier rel. error",
          fourier_check({c: math.sqrt(v) for c, v in g.items()}, m, a, b))
    print("(3) K-control Hilbert-symbol version of the chi12 lemma")
    k_control_symbols()
