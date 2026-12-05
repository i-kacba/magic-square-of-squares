"""Generate square centers on the fixed-x genus-one fibers."""

from collections import Counter
from fractions import Fraction as Q
from math import gcd, isqrt
from quartic_lattice import locally_square
from quartic_orbit import reserved, square, verify_witness


FIBERS = ((52, 165, 173), (88, 105, 137), (60, 221, 229))
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
LAST = 23


def affine_add(p, q, a, b):
    if p is None:
        return q
    if q is None:
        return p
    x, y = p
    t, u = q
    if x == t:
        if y == -u:
            return None
        slope = (3*x*x+2*a*x+b)/(2*y)
    else:
        slope = (u-y)/(t-x)
    X = slope*slope-a-x-t
    return X, slope*(x-X)-y


def square_q(value):
    return square(value.numerator) and square(value.denominator)


def matrix(x, y):
    m,n,r,s = x.numerator,x.denominator,y.numerator,y.denominator
    M = (m*m+n*n)*(r*r+s*s)
    A = 2*r*s*(m*m-n*n)
    D = 2*m*n*(r*r-s*s)
    raw = ((M+A,M-A-D,M+D), (M-A+D,M,M+A-D), (M-D,M+A+D,M-A))
    if M <= abs(A)+abs(D) or not A or not D or abs(A) in (abs(D),2*abs(D)) or abs(D) == 2*abs(A):
        return None
    divisor = gcd(*(isqrt(i) for row in raw for i in row if square(i)))**2
    assert all(i % divisor == 0 for row in raw for i in row)
    grid = tuple(tuple(i//divisor for i in row) for row in raw)
    lines = (*grid, *zip(*grid), tuple(grid[i][i] for i in range(3)), tuple(grid[i][2-i] for i in range(3)))
    sums = tuple(sum(line) for line in lines)
    assert sums == (3*grid[1][1],)*8 and len({i for row in grid for i in row}) == 9
    roots = tuple(tuple(isqrt(i) if square(i) else None for i in row) for row in grid)
    return grid, roots, sums


def fiber(A,B,H):
    assert gcd(A,B) == 1 and A*A+B*B == H*H and A%4 == 0 and B%2 == 1
    x = Q(A,B)
    a,b = 2*(A*A+B*B), 4*A*A*B*B
    P = (Q(2*A*A),Q(4*A*A*H))
    double = affine_add(P,P,a,b)
    assert double[0] == Q((A*A-B*B)**2,4*H*H) and (9*double[0]+3*a).denominator%2 == 0
    counts = Counter()
    best = None
    R = P
    print(f'FIBER {x=} {P=} X(2P)={double[0]} odd range=3..{LAST}', flush=True)
    for index in range(3,LAST+1,2):
        R = affine_add(R,double,a,b)
        X,Y = R
        assert Y*Y == X*(X+2*A*A)*(X+2*B*B)
        z2 = X/(2*B*B)
        assert square_q(z2) and square_q((X+2*B*B)/(2*B*B)) and square_q((X+2*A*A)/(4*B*B))
        z = Q(isqrt(z2.numerator),isqrt(z2.denominator))
        assert z > 0 and z != x
        height_sq = z.numerator**2+z.denominator**2
        height = isqrt(height_sq)
        assert height*height == height_sq
        y = (z+x)/(z-x)
        if reserved(x,y):
            counts['reserved'] += 1
            continue
        if height <= 2**20:
            counts['inside_catalogue'] += 1
            continue
        C,D = 2*(1+x*x)*(z2+x*x),8*x*x*z
        assert square_q(C)
        remaining = (z2+x**4,C+D,C-D)
        mask = tuple(map(square_q,remaining))
        local = tuple(p for p in PRIMES if all(locally_square(q.numerator*q.denominator,p) for q in remaining))
        assert 2 in local
        board = matrix(x,y)
        if board is None:
            counts['collision'] += 1
            continue
        grid,roots,sums = board
        assert sum(value is not None for row in roots for value in row) == 6+sum(mask)
        counts[mask] += 1
        if all(mask):
            verify_witness(x,y)
        rank = (sum(mask),-height)
        if best is None or rank>best[0]:
            best = (rank,index,x,z,y,height,mask,local,grid,roots,sums)
    assert sum(counts.values()) == (LAST-1)//2
    print(f'COUNTS {x=} {dict(counts)}', flush=True)
    return best


if __name__ == '__main__':
    results = tuple(fiber(*f) for f in FIBERS)
    best = max(result for result in results if result is not None)
    _,index,x,z,y,height,mask,local,grid,roots,sums = best
    print(f'BEST {index=} {x=} {z=} {y=} {height=} {mask=} {local=}')
    print('MATRIX',grid)
    print('ROOTS',roots)
    print('SUMS',sums)
