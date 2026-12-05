"""Numerical control for HilbertReciprocity.lean.

Reimplements `hilbertFormula` from Corner5544Pairing.lean literally (Euclidean
division and remainder, Euler criterion) and checks the product formula over
S = {2} together with every prime dividing x*y. Python's // and % agree with
Lean's Int `/` and `%` for the positive divisors used here.
"""
import random
import sys


def vp(p, z):
    z = abs(z)
    v = 0
    while z % p == 0:
        z //= p
        v += 1
    return v


def unit_part(p, n):
    return n // p ** vp(p, n)


def sign(k):
    return 1 if k % 2 == 0 else -1


def hilbert_formula(p, x, y):
    a, b = vp(p, x), vp(p, y)
    u, v = unit_part(p, x), unit_part(p, y)
    if p == 2:
        return sign(((u - 1) // 2) * ((v - 1) // 2) + a * ((v * v - 1) // 8)
                    + b * ((u * u - 1) // 8))
    leg = lambda w: 1 if pow(w % p, (p - 1) // 2, p) == 1 else -1
    return sign(a * b * ((p - 1) // 2)) * leg(u) ** b * leg(v) ** a


def primes_of(n):
    n, out, d = abs(n), set(), 2
    while d * d <= n:
        while n % d == 0:
            out.add(d)
            n //= d
        d += 1
    if n > 1:
        out.add(n)
    return out


def check(x, y):
    support = {2} | primes_of(x) | primes_of(y)
    prod = 1
    for p in support:
        prod *= hilbert_formula(p, x, y)
    real = -1 if x < 0 and y < 0 else 1
    return prod == real


def main():
    rng = random.Random(5544)
    coeffs = [85, -671, -57035, 9997, 44516641, 4453]
    count = 0
    for _ in range(20000):
        x = rng.choice([-1, 1]) * rng.randint(1, 10 ** 6)
        y = rng.choice([-1, 1]) * rng.randint(1, 10 ** 6)
        assert check(x, y), (x, y)
        assert check(x, rng.choice(coeffs)), x
        count += 2
    for x in range(-300, 301):
        for y in range(-300, 301):
            if x and y:
                assert check(x, y), (x, y)
                count += 1
    print(f"product formula holds on {count} pairs")


if __name__ == "__main__":
    sys.exit(main())
