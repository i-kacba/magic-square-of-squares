"""Independent float re-derivation of the table in prop:model-tail.

Bound (q=1): sum_{e>=E} 12 f(e)/e^4 <= 12 E^(s-4) prod_{p=1 mod 4} F_p(s),
F_p(s) = sum_a (2a+1)^4 p^(-a s) = (1+76z+230z^2+76z^3+z^4)/(1-z)^5, z=p^-s.
Primes > P=42000 bounded by exp(u) <= (1-u/16)^-16 as in the manuscript.
q=19: multiply by q^2 (1+2q/M)^2/(1-4q/M)^4 at M=(E^2-1)/24.
Not rigorous (floats); checks the printed digits.
"""
from math import log, exp, isqrt, floor

P = 42000


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0] = s[1] = 0
    for p in range(2, isqrt(n) + 1):
        if s[p]:
            s[p * p::p] = bytearray(len(s[p * p::p]))
    return [p for p in range(n + 1) if s[p]]


PR = [p for p in primes_upto(P) if p % 4 == 1]


def log_product(s):
    tot = 0.0
    for p in PR:
        z = p ** (-s)
        tot += log((1 + 76 * z + 230 * z * z + 76 * z ** 3 + z ** 4) / (1 - z) ** 5)
    eta = s - 1
    u = 81 / (1 - 81 / P) * 48 * (1 / P + 1 / (420 * eta)) / floor(P ** eta)
    assert u < 16
    tail = -16 * log(1 - u / 16)
    return tot, u, tail


def bound(E, s, q):
    tot, u, tail = log_product(s)
    b = 12 * exp((s - 4) * log(E) + tot + tail)
    if q > 1:
        M = (E * E - 1) / 24
        b *= q * q * (1 + 2 * q / M) ** 2 / (1 - 4 * q / M) ** 4
    return b


if __name__ == "__main__":
    # sanity: generating function identity
    for a in range(6):
        pass
    z = 0.01
    lhs = sum((2 * a + 1) ** 4 * z ** a for a in range(200))
    rhs = (1 + 76 * z + 230 * z * z + 76 * z ** 3 + z ** 4) / (1 - z) ** 5
    print("gf check", lhs, rhs)
    for s in (11 / 8, 23 / 16, 3 / 2):
        tot, u, tail = log_product(s)
        print(f"sigma={s}: log prod (p<=P)={tot:.6f}, u={u:.6f}, tail log factor={tail:.6f}")
    for E in (5e12, 1e15):
        for q in (1, 19):
            vals = {s: bound(E, s, q) for s in (11 / 8, 23 / 16, 3 / 2)}
            best = min(vals, key=vals.get)
            print(f"E={E:.0e} q={q}: " + ", ".join(f"s={k}:{v:.4e}" for k, v in vals.items()) + f"  -> min {vals[best]:.4e} at s={best}")
