"""Exact jet calculations for the signed roots of the additive array."""

from fractions import Fraction
from itertools import combinations
from functools import lru_cache
from math import comb, lcm

CELLS = tuple((i, j) for i in (-1, 0, 1) for j in (-1, 0, 1) if i or j)
ORIGIN = (0, 0)
ALL_PLUS = (1,) * len(CELLS)


def monomials(degree):
    # e^(degree-2r-2s-|S|) (a/4)^r (b/4)^s prod((z-e)/2).
    return tuple(
        (r, s, subset)
        for size in range(degree + 1)
        for subset in combinations(range(len(CELLS)), size)
        for r in range((degree - size) // 2 + 1)
        for s in range((degree - size) // 2 + 1 - r)
    )


def powers(depth):
    return tuple((i, n-i) for n in range(depth) for i in range(n+1))


@lru_cache(None)
def jets(degree, depth, signs=ALL_PLUS):
    # x=a/(4e²), y=b/(4e²), f(t)=(sqrt(1+4t)-1)/2.
    single = []
    for (i, j), sign in zip(CELLS, signs):
        z = {ORIGIN: (sign - 1) // 2}
        for r, s in powers(depth)[1:]:
            n = r + s
            catalan = comb(2*n - 2, n - 1) // n
            z[r, s] = sign * (-1)**(n-1) * catalan * comb(n, r) * i**r * j**s
        single.append(tuple((k, v) for k, v in z.items() if v))
    cols = []
    for r, s, subset in monomials(degree):
        series = {(r, s): 1}
        for idx in subset:
            product = {}
            for (i, j), c in series.items():
                for (u, v), d in single[idx]:
                    if i+j+u+v < depth:
                        k = (i+u, j+v)
                        product[k] = product.get(k, 0) + c*d
            series = {k: v for k, v in product.items() if v}
        cols.append(series)
    return tuple(tuple(col.get(k, 0) for col in cols) for k in powers(depth))


def kernel(rows, width):
    basis = {}
    for row in rows:
        v = list(row)
        for p, w in sorted(basis.items()):
            if v[p]:
                q = v[p]
                v = [x-q*y for x, y in zip(v, w)]
        p = next((p for p, x in enumerate(v) if x), None)
        if p is not None:
            v = [Fraction(x, v[p]) for x in v]
            basis[p] = v
    out = []
    for i in range(width):
        if i not in basis:
            v = [0]*width
            v[i] = 1
            for p, w in sorted(basis.items(), reverse=True):
                v[p] = -sum(x*y for x, y in zip(v, w))
            d = lcm(*(Fraction(x).denominator for x in v))
            out.append(tuple(int(d*x) for x in v))
    return out


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def val(n, p=2):
    if n == 0:
        return float('inf')
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


if __name__ == "__main__":
    for d, limit in [(1, 5), (2, 11), (3, 19)]:
        print("degree", d, "width", len(monomials(d)), flush=True)
        for depth in range(2, limit+1):
            space = kernel(jets(d, depth), len(monomials(d)))
            print(depth, len(space), min((sum(map(abs, v)) for v in space), default=None), flush=True)
            if not space:
                break
