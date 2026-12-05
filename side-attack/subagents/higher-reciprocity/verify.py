"""Independent checks of the census, kernels, Rédei reciprocity and field control."""

from collections import Counter
from itertools import product
import argparse
import gzip
import json
from math import gcd, isqrt, prod
import random

import numpy as np

from characters import (gaussian_prime, legendre, mul, redei, redei_parameters, root_mod)
from mine import factor_all
from modular import kernel
from population import progressions, square_root


def check_census(limit=1200):
    groups = progressions(limit)
    for e in range(1, limit + 1):
        expected = {}
        for lo in range(1, e):
            hi = square_root(2 * e * e - lo * lo)
            if hi:
                expected[e * e - lo * lo] = (lo, hi, gcd(lo, e, hi))
        actual = {d: tuple(row[1:4]) for d, row in groups.get(e, {}).items()}
        assert expected == actual, (e, actual, expected)
    print(f"Census cross-check: every centered progression through e={limit}")


def check_kernels():
    rng = random.Random(4200)
    for m in (4, 8):
        for _ in range(70):
            shape = (rng.randint(0, 7), rng.randint(1, 4))
            matrix = np.array([rng.randrange(m) for _ in range(prod(shape))], dtype=np.uint8).reshape(shape)
            _, basis = kernel(matrix, m)
            expected = {v for v in product(range(m), repeat=shape[1]) if not np.any((matrix @ v) % m)}
            actual = set()
            for weights in product(*(range(d) for d, _ in basis)):
                vector = sum((weight * v for weight, (_, v) in zip(weights, basis)),
                             np.zeros(shape[1], dtype=np.uint8))
                actual.add(tuple(int(v) % m for v in vector))
            assert actual == expected and len(expected) == prod(d for d, _ in basis)
    print("Kernel cross-check: exhaustive coefficients on 140 small matrices")


def rnorm(z):
    a, b = z
    return a*a - 2*b*b


def rounded(num, den):
    if den < 0:
        num, den = -num, -den
    return (num + den // 2) // den


def rprime(l):
    s = root_mod(2, l)
    z, w = (l, 0), (-s, 1)
    while w != (0, 0):
        a, b = mul(z, (w[0], -w[1]), 2)
        n = rnorm(w)
        q = (rounded(a, n), rounded(b, n))
        u, v = mul(q, w, 2)
        z, w = w, (z[0] - u, z[1] - v)
    assert abs(rnorm(z)) == l
    return z if rnorm(z) > 0 else mul(z, (1, 1), 2)


def swapped_redei(parameters, target_parts):
    d, _, _, n, support = parameters
    primes = tuple(l for l, v in target_parts
                   if v % 2 and l % 8 == 1 and all(legendre(l, ell) == 1 for ell in support))
    if not primes or n == 1:
        return None
    z = (1, 0)
    for l in primes:
        w = rprime(l) if d == 2 else gaussian_prime(l, root_mod(-1, l))
        z = mul(z, w, d)
    c = prod(primes)
    assert z[0]**2 - d*z[1]**2 == c
    _, a, b, _, _ = redei_parameters(d, *z, {c: [(p, 1) for p in primes]})
    value = 0
    for p in (p for p in support if n % p == 0):
        assert legendre(c, p) == 1
        s = root_mod(d, p)
        residue = legendre(a + b*s, p)
        assert residue != 0 and residue == legendre(a - b*s, p)
        value += residue == -1
    if n < 0:
        assert d == 2 and a*a > 2*b*b
        value += a < 0
    return value % 2


def check_redei(path):
    boards = []
    with (gzip.open if path.endswith(".gz") else open)(path, "rt") as source:
        for line in source:
            row = json.loads(line)
            if row["eligible"]:
                boards.append(row)
                if len(boards) == 400:
                    break
    factors = factor_all(boards)
    checks = Counter()
    for row in boards:
        params = [("unit", (2, 1, 1, -1, ()))]
        for line in (row["x"], row["y"]):
            _, _, _, _, p, q = line
            params.extend((label, redei_parameters(d, a, b, factors))
                          for label, d, a, b in (("Gaussian", -1, p, q),
                                                ("positive real", 2, p+q, q),
                                                ("signed real", 2, p-q, q)))
        for label, datum in params:
            for t in row["t"]:
                actual = swapped_redei(datum, factors[t])
                if actual is not None:
                    assert actual == redei(datum, factors[t]), (row, t, label, datum)
                    checks[label] += 1
    print(f"Rédei reciprocity cross-check: {dict(checks)}")


def check_controls():
    from sympy import expand, sqrt

    m, x, y = 425, 104, 304
    board = [[529, 17, 729], [625, 425, 225], [121, 833, 321]]
    roots = [[23, sqrt(17), 27], [25, 5*sqrt(17), 15], [11, 7*sqrt(17), sqrt(321)]]
    assert all(expand(roots[i][j]**2) == board[i][j] for i, j in product(range(3), repeat=2))
    sums = [sum(row) for row in board] + list(map(sum, zip(*board)))
    sums += [sum(board[i][i] for i in range(3)), sum(board[i][2-i] for i in range(3))]
    assert set(sums) == {3*m}
    assert {m+s*x+r*y for s, r in product((-1, 1), repeat=2)} == {17, 225, 625, 833}
    for p in (3, 5):
        assert 225 % p**2 == 0 and legendre(2, p) == -1 and 17 % p == 2
    assert pow(49, (5-1)//4, 5) == 4
    print("Controls: K square and its rational inert-prime failure, and raw quartic of 49 mod 5")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", default="boards.jsonl.gz")
    args = parser.parse_args()
    check_census()
    check_kernels()
    check_redei(args.data)
    check_controls()
