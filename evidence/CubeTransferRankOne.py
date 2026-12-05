"""Rank-one progressions on the common congruent model, over all twists.

A magic square of squares in Bremner's normal form has grid entries
m + i*a + j*b (i, j in {-1, 0, 1}).  Each grid row i is a progression of three
squares with common difference b, so x_i = m + i*a lies on E_b: y^2 = x^3 - b^2 x.
Dividing by b moves every twist onto E: Y^2 = X^3 - X with rational
X_i = x_i / b and X_{-1} + X_1 = 2 X_0.

This script assumes that the three points span a subgroup of rank at most one:
P_i = k_i G + t_i with integers k_i and 2-torsion t_i.  X(P_i) is a rational
function of u = X(G).  For each multiplier vector and torsion choice, every
rational solution u is found as a rational root of one integer polynomial.
This covers every twist class and every height.  For each surviving point the
script tests the magic-square conditions d*X_i, d*(X_i - 1), d*(X_i + 1) in
Q^2 (d is the twist class of G).

Usage: python3 -B CubeTransferRankOne.py K
"""
import json
import sys
import time
from fractions import Fraction
from math import gcd

import cypari2

pari = cypari2.Pari()
pari.allocatemem(2 * 10**9)
x = pari("x")

E = pari.ellinit([-1, 0])


def f(n):
    """PARI division polynomial f_n for E (f_n = psi_n for odd n, psi_n*2Y for even n)."""
    return pari.elldivpol(E, n)


CUBIC = x**3 - x


def mult_x(n):
    """X([n]G) as a rational function of X(G), for n >= 1."""
    if n == 1:
        return x
    if n % 2:
        return x - f(n - 1) * f(n + 1) / (4 * CUBIC * f(n) ** 2)
    return x - f(n - 1) * f(n + 1) * 4 * CUBIC / f(n) ** 2


TORSION = {
    "O": lambda X: X,
    "T0": lambda X: -1 / X,
    "T1": lambda X: (X + 1) / (X - 1),
    "Tm1": lambda X: (1 - X) / (1 + X),
}
TORSION_X = {"T0": 0, "T1": 1, "Tm1": -1}


def point_x(k, t, cache):
    """X(k G + t) as a rational function of u = X(G); k = 0 means the torsion point t."""
    if k == 0:
        return pari(TORSION_X[t])
    return TORSION[t](cache[k])


def to_fraction(z):
    return Fraction(int(pari.numerator(z)), int(pari.denominator(z)))


def eval_frac(rat, u):
    """Evaluate a PARI rational function at a rational u; None at a pole."""
    num = pari.numerator(rat)
    den = pari.denominator(rat)
    uu = pari(f"{u.numerator}/{u.denominator}")
    dv = pari.subst(den, "x", uu)
    if dv == 0:
        return None
    return to_fraction(pari.subst(num, "x", uu) / dv)


def squarefree_class(q):
    """Signed squarefree part of a nonzero rational."""
    n = q.numerator * q.denominator
    s = -1 if n < 0 else 1
    core = int(pari.core(abs(n)))
    return s * core


def is_rational_square(q):
    return q >= 0 and int(pari.issquare(q.numerator)) and int(pari.issquare(q.denominator))


def self_check(cache):
    """Compare the multiplication and translation formulas with PARI's group law on E_5."""
    E5 = pari.ellinit([-25, 0])
    G = [-4, 6]  # 6^2 = (-4)^3 + 100, so u = X(G) = -4/5 on the common model
    u = Fraction(-4, 5)
    torsion_points = {"O": [0], "T0": [0, 0], "T1": [5, 0], "Tm1": [-5, 0]}
    for k, rat in cache.items():
        for t, T in torsion_points.items():
            P = pari.elladd(E5, pari.ellmul(E5, G, k), T)
            assert P != [0], (k, t)
            assert to_fraction(P[0] / 5) == eval_frac(TORSION[t](rat), u), (k, t)
    # Planted-root control: shift the progression by its value at u and require the
    # root finder to recover u for every multiplier vector and torsion choice.
    uu = pari("-4/5")
    planted = 0
    ks = [k for k in sorted(cache) if k <= 5]
    for km in ks:
        for k0 in ks:
            for kp in ks:
                for tm, t0, tp in (("O", "O", "O"), ("T1", "O", "Tm1"), ("T0", "T1", "O")):
                    F = point_x(km, tm, cache) + point_x(kp, tp, cache) - 2 * point_x(k0, t0, cache)
                    if F == 0:
                        continue
                    G = F - pari.subst(F, "x", uu)
                    assert uu in list(pari.nfroots(None, pari.numerator(G))), (km, k0, kp, tm, t0, tp)
                    planted += 1
    return planted


def main():
    K = int(sys.argv[1])
    start = time.perf_counter()
    cache = {k: mult_x(k) for k in range(1, K + 1)}
    planted = self_check(cache)
    torsions = list(TORSION)
    vectors = 0
    polys = 0
    found = []
    for k0 in range(0, K + 1):
        for km in range(0, K + 1):
            for kp in range(km, K + 1):
                if gcd(gcd(km, k0), kp) != 1:
                    continue
                vectors += 1
                for tm in torsions:
                    for t0 in torsions:
                        for tp in torsions:
                            if (km == 0 and tm == "O") or (k0 == 0 and t0 == "O") or (kp == 0 and tp == "O"):
                                continue
                            if km == kp and tp < tm:
                                continue  # symmetric with the swapped choice
                            F = point_x(km, tm, cache) + point_x(kp, tp, cache) - 2 * point_x(k0, t0, cache)
                            if F == 0:
                                found.append({"k": [km, k0, kp], "t": [tm, t0, tp], "identity": True})
                                continue
                            polys += 1
                            num = pari.numerator(F)
                            if pari.type(num) != "t_POL":
                                continue  # nonzero constant
                            for r in pari.nfroots(None, num):
                                u = to_fraction(r)
                                if u in (0, 1, -1):
                                    continue  # G is 2-torsion
                                Xs = [eval_frac(point_x(k, t, cache), u) for k, t in ((km, tm), (k0, t0), (kp, tp))]
                                if any(X is None for X in Xs):
                                    continue  # some P_i is the origin
                                if Xs[0] + Xs[2] != 2 * Xs[1]:
                                    continue  # root of the numerator only through a pole cancellation
                                d = squarefree_class(u**3 - u)
                                collision = Xs[0] == Xs[1] or Xs[1] == Xs[2]
                                centre_zero = Xs[1] == 0
                                magic = all(
                                    is_rational_square(d * v)
                                    for X in Xs
                                    for v in (X, X - 1, X + 1)
                                )
                                found.append({
                                    "k": [km, k0, kp], "t": [tm, t0, tp],
                                    "u": str(u), "d": d,
                                    "X": [str(X) for X in Xs],
                                    "collision": collision, "centre_zero": centre_zero,
                                    "magic": magic,
                                })
    admissible = [r for r in found if not r.get("identity") and not r["collision"] and not r["centre_zero"]]
    print(json.dumps({"K": K, "primitive_vectors": vectors, "polynomials": polys,
                      "planted_controls": planted,
                      "records": len(found), "admissible": len(admissible),
                      "magic": sum(r["magic"] for r in admissible),
                      "seconds": round(time.perf_counter() - start, 1)}))
    for r in found:
        print(json.dumps(r))


if __name__ == "__main__":
    main()
