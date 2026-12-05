"""Exact elliptic orbits for the coupled-abscissa quartic."""

from fractions import Fraction as Q
from math import gcd, isqrt
from collections import Counter
import sys


FIBERS = ((20, 21, 29), (12, 35, 37), (28, 45, 53), (36, 77, 85), (60, 91, 109))
PRIMES = (7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
OLD_LIMIT = 2**20
SELECTED = (FIBERS[0], FIBERS[3])
LIMIT = 24


def add(p, q, k, prime=None):
    if p is None:
        return q
    if q is None:
        return p
    x, y = p
    u, v = q
    if x == u:
        sum_y = (y + v) % prime if prime else y + v
        if sum_y == 0:
            return None
        a, b = 3*x*x+k, 2*y
    else:
        a, b = v-y, u-x
    slope = a*pow(b, -1, prime) % prime if prime else a/b
    X = slope*slope-x-u
    Y = slope*(x-X)-y
    return (X % prime, Y % prime) if prime else (X, Y)


def residue_table(A, B, H, prime):
    if 2*A*B % prime == 0:
        return ()
    k = (A*B)**2 % prime
    P = (B*B % prime, B*B*H % prime)
    inv_B2 = pow(B*B, -1, prime)
    z = A*pow(B, -1, prime) % prime
    squares = {i*i % prime for i in range(prime)}
    rows = []
    R = None
    while True:
        if R is None:
            values = (2, 2, 2)
            regular = False
        else:
            t = R[0]*inv_B2 % prime
            center = 2*(1+t)*(z*z+t)
            values = tuple(value % prime for value in (center, center+8*z*t, center-8*z*t))
            regular = t not in (0, 1, z*z % prime)
        rows.append((all(value in squares for value in values), regular and all(values)))
        R = add(R, P, k, prime)
        if R is None:
            return rows
        assert len(rows) <= prime+1+2*isqrt(prime)+2


def scout():
    for A, B, H in FIBERS:
        tables = {p: residue_table(A, B, H, p) for p in PRIMES if A*B % p}
        print(f'FIBER {A}/{B} H={H}')
        print('prime period admissible regular_unit')
        for prime, table in tables.items():
            print(prime, len(table), sum(ok for ok, _ in table), sum(ok and regular for ok, regular in table))
        # These are actual nP with all selected good-prime tests, including permitted boundary reductions.
        print('odd indices passing 7..31:', [n for n in range(3, 64, 2)
              if all(t[n % len(t)][0] for p, t in tables.items() if p <= 31)])


def square(value):
    return value >= 0 and isqrt(value)**2 == value


def square_q2(value):
    assert value > 0
    v = (value & -value).bit_length() - 1
    return v % 2 == 0 and (value >> v) % 8 == 1


def reserved(x, y):
    return any(abs(t) in (Q(15, 8), Q(8, 15), Q(23, 7), Q(7, 23)) for t in (x, y))


def orbit(A, B, H):
    assert A > 0 and B > 0 and gcd(A, B) == 1 and A*A+B*B == H*H
    assert A % 2 == 0 and B % 2 == 1
    z = Q(A, B)
    k = (A*B)**2
    P = (Q(B*B), Q(B*B*H))
    assert add(P, P, k)[0] == Q((B*B-A*A)**2, 4*H*H)
    assert add(P, P, k)[0].denominator > 1
    tables = {p: residue_table(A, B, H, p) for p in PRIMES if A*B % p}
    counts = Counter()
    small_prime_indices, q2_indices, joint_indices, regular_controls = [], [], [], []
    R = P
    print(f'FIBER {z} integral_seed={tuple(map(int,P))} range=2..{LIMIT}')
    for index in range(2, LIMIT+1):
        R = add(R, P, k)
        X, Y = R
        assert Y*Y == X*(X*X+k)
        t = X/B**2
        assert square(t.numerator) and square(t.denominator)
        m, n = isqrt(t.numerator), isqrt(t.denominator)
        x = Q(m, n)
        assert x > 0 and x != 1 and x != z
        y = (z+x)/(z-x)
        if reserved(x, y):
            counts['reserved'] += 1
            continue
        W = B*B*m**4+A*A*n**4
        C = 2*(m*m+n*n)*(A*A*n*n+B*B*m*m)
        D = 8*A*B*m*m*n*n
        assert square(W)
        assert C == 2*(1+x*x)*(z*z+x*x)*(B*n*n)**2
        assert D == 8*z*x*x*(B*n*n)**2
        u, v = 2*(x*x-1)*(z*z-x*x)*(B*n*n)**2/C, Q(D, C)
        assert abs(u)+v < 1 and u != 0 and v > 0
        if abs(u) in (v, 2*v) or v == 2*abs(u):
            counts['collision'] += 1
            continue
        q = x*x/z
        height_sq = q.numerator**2+q.denominator**2
        height = isqrt(height_sq)
        assert height*height == height_sq
        mask = tuple(square(value) for value in (C,C+D,C-D))
        counts[mask] += 1
        counts['above_catalogue' if height > OLD_LIMIT else 'inside_catalogue'] += 1
        if index % 2 == 0:
            assert m % 2 == 1 and n % 2 == 0 and C % 4 == 2
        local_small = all(table[index % len(table)][0] for p, table in tables.items() if p <= 31)
        local_two = all(square_q2(value) for value in (C,C+D,C-D))
        if local_two:
            q2_indices.append(index)
        if local_small:
            small_prime_indices.append(index)
        if local_small and local_two:
            joint_indices.append(index)
        if index in (2, 3) or local_small:
            regular = [p for p,tbl in tables.items() if all(tbl[index % len(tbl)])]
            if regular:
                regular_controls.append((index, regular))
            print(f'CHECK {index=} h(q)_bits={height.bit_length()} {mask=} {local_small=} {local_two=} {regular=}')
        if index in (2, 3):
            print(f'EXPLICIT {index=} {x=} {q=} h(q)={height}')
        if any(mask):
            print(f'IMPROVEMENT {index=} {x=} {q=} {height=} {mask=}', flush=True)
        if all(mask):
            verify_witness(x, y)
    print(f'{small_prime_indices=} {q2_indices=} {joint_indices=} {regular_controls=}')
    print(dict(counts))
    assert sum(count for key,count in counts.items() if isinstance(key, tuple)) + counts['collision'] + counts['reserved'] == LIMIT-1


def verify_witness(x, y):
    m, n, r, s = x.numerator, x.denominator, y.numerator, y.denominator
    C = (m*m+n*n)*(r*r+s*s)
    A = 2*r*s*(m*m-n*n)
    B = 2*m*n*(r*r-s*s)
    grid = ((C+A, C-A-B, C+B), (C-A+B, C, C+A-B), (C-B, C+A+B, C-A))
    entries = {value for row in grid for value in row}
    assert len(entries) == 9 and all(value > 0 and square(value) for value in entries)
    lines = (*grid, *zip(*grid), tuple(grid[i][i] for i in range(3)), tuple(grid[i][2-i] for i in range(3)))
    sums = tuple(sum(line) for line in lines)
    assert sums == (3*C,) * 8
    roots = tuple(tuple(isqrt(value) for value in row) for row in grid)
    print(f'WITNESS {grid=} {roots=} {sums=}', flush=True)
    raise SystemExit(0)


if __name__ == '__main__':
    if sys.argv[1:] == ['scout']:
        scout()
    else:
        for selection in SELECTED:
            orbit(*selection)
