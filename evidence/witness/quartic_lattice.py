"""Independent mixed combinations on the quartic fibers with AB=420."""

from collections import Counter
from fractions import Fraction as Q
from math import isqrt
from quartic_orbit import add, reserved, square, verify_witness


FIBERS = ((12, 35, 37), (20, 21, 29))
K = 420**2
P = (Q(1225), Q(45325))
Q1 = (Q(441), Q(12789))
BOUND = 8
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)


def neg(point):
    return point[0], -point[1]


def multiples(point):
    points = [None]
    for _ in range(BOUND):
        points.append(add(points[-1], point, K))
    return points


def locally_square(value, prime):
    assert value > 0
    exponent = 0
    while value % prime == 0:
        value //= prime
        exponent += 1
    if exponent % 2:
        return False
    return value % 8 == 1 if prime == 2 else pow(value, (prime-1)//2, prime) == 1


def normalized_isogeny(point):
    X, Y = point
    return (X+K/X)/4, Y*(1-K/X**2)/8


def independence_inputs():
    R, S = (Q(-90), Q(1800)), (Q(240), Q(1800))
    coefficient = -210**2
    assert all(y*y == x*(x*x+coefficient) for x,y in (R,S))
    sum_rs = add(R, S, coefficient)
    images = normalized_isogeny(P), normalized_isogeny(Q1)
    doubles = add(sum_rs,sum_rs,coefficient), add(R,R,coefficient)
    assert all(image == double or image == neg(double) for image,double in zip(images,doubles))
    print(f'{P=} {Q1=} E210_images={images}')
    print(f'X(P+Q1)={add(P,Q1,K)[0]} X(2P)={add(P,P,K)[0]} X(2Q1)={add(Q1,Q1,K)[0]}')


def check_candidate(X, Y, A, B, counters):
    z = Q(A, B)
    t = X/B**2
    assert Y**2 == X*(X*X+K) and t > 0
    assert square(t.numerator) and square(t.denominator)
    m,n = isqrt(t.numerator),isqrt(t.denominator)
    x = Q(m,n)
    assert x not in (1,z)
    y = (z+x)/(z-x)
    if reserved(x,y):
        counters['reserved'] += 1
        return None
    slope = X/420
    height_sq = slope.numerator**2+slope.denominator**2
    height = isqrt(height_sq)
    assert height*height == height_sq
    if height <= 2**20:
        counters['inside_catalogue'] += 1
        return None
    W = B**2*m**4+A**2*n**4
    C = 2*(m*m+n*n)*(A*A*n*n+B*B*m*m)
    offset = 2*(m*m-n*n)*(A*A*n*n-B*B*m*m)
    D = 8*A*B*m*m*n*n
    assert square(W) and square(C+offset) and square(C-offset)
    assert C > abs(offset)+D and offset != 0 and D > 0
    if abs(offset) in (D,2*D) or D == 2*abs(offset):
        counters['collision'] += 1
        return None
    values = (C,C+D,C-D)
    mask = tuple(map(square, values))
    passed = tuple(p for p in PRIMES if all(locally_square(value,p) for value in values))
    counters[mask] += 1
    counters['pass_Q2'] += 2 in passed
    counters['pass_all_Qp'] += len(passed) == len(PRIMES)
    if all(mask):
        verify_witness(x,y)
    return x, slope, height, mask, passed, values


def lattice(A, B, H):
    assert A*B == 420 and A*A+B*B == H*H
    a_points,b_points = multiples(P),multiples(Q1)
    counters = Counter()
    best = None
    local_controls = []
    for m in range(1,BOUND+1):
        for n in range(-BOUND,BOUND+1):
            if n == 0:
                continue
            S = b_points[abs(n)]
            X,Y = add(a_points[m], S if n > 0 else neg(S), K)
            data = check_candidate(X,Y,A,B,counters)
            if data is None:
                continue
            x,slope,height,mask,passed,values = data
            assert (2 in passed) == ((m+n)%8 in (1,7))
            if (m+n)%2 == 0:
                assert x.denominator%2 == 0 and all(value%4 == 2 for value in values)
                counters['even_sum_obstruction'] += 1
            if len(passed) == len(PRIMES):
                local_controls.append((m,n))
            key = (sum(mask),len(passed),-height.bit_length())
            if best is None or key > best[0]:
                best = (key,m,n,x,slope,height,mask,passed)
    counted = sum(count for label,count in counters.items() if isinstance(label,tuple))
    assert counted+sum(counters[label] for label in ('reserved','inside_catalogue','collision')) == 2*BOUND*BOUND
    print(f'FIBER {A}/{B} tested={counted} counts={dict(counters)} local_controls={local_controls}')
    print('BEST',best,flush=True)


if __name__ == '__main__':
    independence_inputs()
    for fiber in FIBERS:
        lattice(*fiber)
