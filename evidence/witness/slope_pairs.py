"""Pair Pythagorean leg ratios in the same rational squareclass."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
import sys


def squarefree_parts(limit):
    parts = list(range(limit + 1))
    for k in range(2, isqrt(limit) + 1):
        square = k * k
        for n in range(square, limit + 1, square):
            while parts[n] % square == 0:
                parts[n] //= square
    return parts


def catalogue(bound):
    classes = defaultdict(list)
    sf = squarefree_parts(2 * isqrt(bound))
    for r in range(2, isqrt(bound - 1) + 1):
        for s in range(1 + r % 2, min(r - 1, isqrt(bound - r*r)) + 1, 2):
            if gcd(r, s) != 1:
                continue
            even, odd = (r, s) if r % 2 == 0 else (s, r)
            d = sf[2*even] * sf[odd] * sf[r+s] * sf[r-s]
            a, b = 2*r*s, r*r-s*s
            classes[d].append((max(a, b), min(a, b), r*r+s*s))
    return classes


def square(n):
    return n >= 0 and isqrt(n)**2 == n


def abs_two_valuation(slope):
    product = slope.numerator * slope.denominator
    return (product & -product).bit_length() - 1


def classify(d, p, q, counts, best):
    x2 = p*q
    assert square(x2.numerator) and square(x2.denominator)
    x = Fraction(isqrt(x2.numerator), isqrt(x2.denominator))
    y = (p+x)/(p-x)
    assert x > 1 and y > 1 and x*(y+1)/(y-1) == p and x*(y-1)/(y+1) == q
    if x in (Fraction(15, 8), Fraction(23, 7)) or y in (Fraction(15, 8), Fraction(23, 7)):
        counts['reserved'] += 1
        return best
    m, n = x.numerator, x.denominator
    r, s = y.numerator, y.denominator
    M = (m*m+n*n)*(r*r+s*s)
    A = (m*m-n*n)*2*r*s
    B = 2*m*n*(r*r-s*s)
    assert A > 0 and B > 0 and square(M+A) and square(M-A)
    assert all(square(M+edge) for edge in (-A-B, A+B, A-B, B-A))
    if M <= A+B or A in (B, 2*B) or B == 2*A:
        counts['other_collision_or_boundary'] += 1
        return best
    mask = (square(M), square(M+B), square(M-B))
    dyadic_obstruction = abs_two_valuation(p) != abs_two_valuation(q)
    if dyadic_obstruction:
        assert (M % 4, B % 4) == (2, 0) and not any(mask)
    counts[dyadic_obstruction, mask] += 1
    score = 2 + sum(mask)
    if score > best:
        print(f'BEST tests={score} class={d} p={p} q={q} x={x} y={y} M={M} A={A} B={B} mask={mask}', flush=True)
    if all(mask):
        verify_witness(M, A, B)
    return max(best, score)


def verify_witness(M, A, B):
    grid = ((M+A, M-A-B, M+B), (M-A+B, M, M+A-B), (M-B, M+A+B, M-A))
    values = {value for row in grid for value in row}
    assert len(values) == 9 and all(value > 0 and square(value) for value in values)
    lines = (*grid, *zip(*grid), tuple(grid[i][i] for i in range(3)), tuple(grid[i][2-i] for i in range(3)))
    sums = tuple(sum(line) for line in lines)
    assert sums == (3*M,) * 8
    roots = tuple(tuple(isqrt(value) for value in row) for row in grid)
    print(f'WITNESS {grid=} {roots=} {sums=}', flush=True)
    raise SystemExit(0)


def run(bound):
    classes = catalogue(bound)
    sizes = Counter(map(len, classes.values()))
    total = sum(size * count for size, count in sizes.items())
    candidate_pairs = sum(size*(size-1)*count for size, count in sizes.items())
    print(f'{bound=} primitive={total} slopes={2*total} class_sizes_in_triangles={sorted(sizes.items())}', flush=True)
    print(f'reciprocal_degeneracies={total} canonical_pairs={candidate_pairs}', flush=True)
    counts = Counter()
    best = 0
    for d, group in classes.items():
        if len(group) < 2:
            continue
        for (u, v, _), (w, k, _) in combinations(group, 2):
            p, q = sorted((Fraction(u, v), Fraction(w, k)), reverse=True)
            assert p > q > 1
            best = classify(d, p, q, counts, best)
            best = classify(d, p, 1/q, counts, best)
    assert sum(counts.values()) == candidate_pairs
    for label, count in sorted(counts.items(), key=lambda entry: str(entry[0])):
        print(f'{label}: {count}')
    center_squares = sum(count for key, count in counts.items() if isinstance(key, tuple) and key[1][0])
    print(f'{best=} M_square={center_squares}')


if __name__ == '__main__':
    run(int(sys.argv[1]))
