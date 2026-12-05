
"""Exact corner-only fractional-linear search on two nine-root sources."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, lcm
from sys import argv

from sympy import Poly, QQ, Symbol

from WitnessRootRotations import SEEDS

X = Symbol("h")
PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47)
LINES = ((0,1,2), (3,4,5), (6,7,8), (0,3,6), (1,4,7), (2,5,8), (0,4,8), (2,4,6))


def eval_poly(coeffs, h):
    value = 0
    for a in reversed(coeffs):
        value = value*h + a
    return value


def pair_coefficients(a, b):
    """E and DP for g_a = a/(a-h), g_b = b/(b-h)."""
    s, p = a+b, a*b
    return (2*p*p, -2*p*s, s*s-2*p), (2*p*p, -3*p*s, s*s+2*p, -s)


def eliminant(a, b, d, e):
    ep, dp = pair_coefficients(a, b)
    eq, dq = pair_coefficients(d, e)
    result = [0]*6
    for i, (p, q) in enumerate(zip(ep, eq)):
        for j, (r, s) in enumerate(zip(dp, dq)):
            result[i+j] += p*s-q*r
    assert result[0] == 0
    return result[1:]  # Cancel the prohibited root h=0.


def rational_offsets(coeffs, stats):
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
    assert coeffs  # Each pair has two poles unique to that pair.
    degree = len(coeffs)-1
    stats["degree "+str(degree)] += 1
    content = gcd(*coeffs)
    f = [a//content for a in coeffs]
    for p in PRIMES:
        residues = [a % p for a in f]
        # The projective point at infinity must also fail.
        if residues[-1] and all(eval_poly(residues, v) % p for v in range(p)):
            stats["excluded mod "+str(p)] += 1
            return
    stats["exact factorization"] += 1
    yield from map(Q, Poly.from_list(f[::-1], X, domain=QQ).ground_roots())


def squares_for(center, others, h, stats):
    offsets = tuple(s-center for s in others)
    if h is None:  # Affine chart, with v = output at the centre.
        g = offsets
    else:
        if h == 0 or h in offsets:
            stats["prohibited pole"] += 1
            return
        g = tuple(a/(a-h) for a in offsets)
    a, b, d, e = map(Q, g)
    if a+b == 0 or d+e == 0:
        stats["zero shift coefficient"] += 1
        return
    w = -(a*a+b*b)/(2*(a+b))
    if 2*w*(d+e)+d*d+e*e:
        return
    assert w
    stats["affine diagonals" if h is None else "finite diagonals"] += 1
    x, opposite_x, y, opposite_y = ((1+v/w)**2 for v in (a,b,d,e))
    assert x+opposite_x == y+opposite_y == 2
    # The normalized transform gives centre 1.
    grid = (x, 3-x-y, y, 1-x+y, Q(1), 1+x-y, opposite_y, x+y-1, opposite_x)
    assert all(sum(grid[i] for i in line) == 3 for line in LINES)
    return grid, w-center if h is None else w/h+1/h


def square_root(q):
    if q <= 0:
        return None
    n, d = isqrt(q.numerator), isqrt(q.denominator)
    return Q(n,d) if n*n == q.numerator and d*d == q.denominator else None


def record(grid, name, center, corners, h, shift, stats, best):
    if min(grid) <= 0:
        stats["nonpositive"] += 1
        return best
    if len(set(grid)) != 9:
        stats["repeated"] += 1
        return best
    roots = tuple(map(square_root, grid))
    score = sum(r is not None for r in roots)
    bucket = ("positive distinct affine " if h is None else "positive distinct finite ")+str(score)
    stats[bucket] += 1
    if score > best or stats[bucket] == 1:
        print("BEST", name, "seed", (center, *corners),
              "pole", None if h is None else center+h, "shift", shift,
              "score", score, "grid", tuple(map(str, grid)), flush=True)
    if score == 9:
        scale = lcm(*(r.denominator for r in roots))
        ints = [int(scale*r) for r in roots]
        common = gcd(*ints)
        grid = tuple((r//common)**2 for r in ints)
        sums = tuple(sum(grid[i] for i in line) for line in LINES)
        assert len(set(grid)) == 9 and min(grid) > 0 and len(set(sums)) == 1
        print("FULL", grid, sums, flush=True)
        raise SystemExit(90)
    return max(best, score)


def search(name, start, stop):
    roots = tuple(a for row in SEEDS[name] for a in row)
    stats = Counter()
    best = 0
    for ci in range(start, stop):
        center = roots[ci]
        for group in combinations([i for i in range(9) if i != ci], 4):
            first, *rest = group
            for partner in rest:
                order = (first,partner,*(i for i in rest if i != partner))
                for mask in range(16):
                    corners = tuple((-1 if mask>>j & 1 else 1)*roots[i]
                                    for j,i in enumerate(order))
                    stats["configurations"] += 1
                    h_values = rational_offsets(
                        eliminant(*(a-center for a in corners)), stats
                    )
                    for h in chain_affine(h_values):
                        if h is not None:
                            stats["finite rational residual roots"] += 1
                        record_grid = squares_for(center, corners, h, stats)
                        if record_grid is not None:
                            grid, shift = record_grid
                            best = record(grid, name, center, corners, h, shift, stats, best)
        print("centre", ci, "summary", sorted(stats.items()), flush=True)
    print("FINAL", name, start, stop, sorted(stats.items()), "best", best, flush=True)


def chain_affine(finite):
    yield None
    yield from finite


def control():
    # Rational opposite pairs from rotations of (1,1) by the 12:1
    # and 16:1 tangent half-angle parameters.
    targets = (Q(1), Q(119,145), Q(167,145), Q(223,257), Q(287,257))
    inverses = tuple(1/q for q in targets)
    scale = lcm(*(q.denominator for q in inverses))
    center, *corners = (int(q*scale) for q in inverses)
    stats = Counter()
    polynomial = eliminant(*(s-center for s in corners))
    h = Q(-center)
    assert h in set(rational_offsets(polynomial, stats))
    grid, shift = squares_for(center, corners, h, stats)
    assert shift == 0 and min(grid) > 0 and len(set(grid)) == 9
    record(grid, "control", center, corners, h, shift, stats, 0)
    print("FINAL control", sorted(stats.items()), flush=True)


if __name__ == "__main__":
    if argv[1] == "control":
        control()
    else:
        search(argv[1], int(argv[2]), int(argv[3]))
