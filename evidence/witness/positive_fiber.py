"""Exact orbit experiment for the fixed offset 2184/7225."""

from fractions import Fraction as Q
from math import gcd, isqrt
from subprocess import run

from offset_ratio_elliptic import add, root


A, B, M = 2184, 7225, 6887
Z, W = Q(A, B), Q(M, B)
P_INT = (Q(50851423909827450, 57501889), Q(11093503971748568409953550, 436036824287))
P = (P_INT[0] / B**2, P_INT[1] / B**3)
T = (1 + W, W * (1 + W))
TORSION = (None, (Q(0), Q(0)), (Z**2, Q(0)), (Q(1), Q(0)))


def on_curve(point):
    if point is None:
        return True
    x, y = point
    return y**2 == x * (x - 1) * (x - Z**2)


def rank_and_torsion():
    gp = f'''
E = ellinit([0,-({A}^2+{B}^2),0,{A}^2*{B}^2,0]);
P = [{P_INT[0]}, {P_INT[1]}];
print("RANK ", ellrank(E)[1..3]);
print("TORSION ", elltors(E)[1..2]);
print("SATURATION 19 ", ellsaturation(E,[P],19));
r(s,t,u) = ellrank(ellinit([0,s+t+u,0,s*t+s*u+t*u,s*t*u]))[1..3];
s=({B}-{A})^2; t={M}^2; u=({B}+{A})^2;
print("SHIFTED TRIPLES ", [r(0,s,t), r(0,s,u), r(0,t,u), r(s,t,u)]);
quit
'''
    evidence = run(['gp', '-fq'], input=gp, text=True, capture_output=True, check=True, timeout=20)
    print(evidence.stdout.strip())
    assert not evidence.stderr and 'RANK [1, 1, 0]' in evidence.stdout
    assert 'TORSION [8, [4, 2]]' in evidence.stdout
    assert 'SHIFTED TRIPLES [[1, 1, 0], [1, 1, 0], [1, 1, 0], [3, 3, 0]]' in evidence.stdout
    doubled = add(P, P, Z)
    short_x = 9 * B**2 * doubled[0] - 3 * (A**2 + B**2)
    assert short_x.denominator > 1
    print(f'NONINTEGRAL SHORT x(2P)={short_x}')
    for prime in (3, 5, 7, 13, 17):
        valuation = 0
        for term, sign in ((P_INT[0].numerator, 1), (P_INT[0].denominator, -1)):
            while term % prime == 0:
                valuation += sign
                term //= prime
        if valuation % 2:
            print(f'SEED v_{prime}(integral X)={valuation}')
            break
    else:
        raise AssertionError('Expected an odd valuation at an odd prime')


def recover(point):
    X, Y = point
    D = X**2 - 2*Z**2*X + Z**2
    x, y = abs((X**2 - 2*X + Z**2) / D), abs(2*W*Y / D)
    u, v = x * Z, y * W
    H = x.denominator
    assert x*x+y*y == 1 and D > 0
    assert (y * H).denominator == 1
    assert gcd(x.numerator, int(y * H)) == 1
    assert (1-u)*(1+u) >= 0 and (1-v)*(1+v) >= 0
    corners = tuple(root(value) is not None for value in (1-u, 1+u, 1-v, 1+v))
    assert (root(D) is not None) == (corners[0] and corners[1])
    distinct = u > 0 and v > 0 and u+v < 1 and u not in (v, 2*v, v/2)
    if distinct and all(corners):
        verify_grid(u, v)
    return x, y, (distinct, x.numerator % 2 == 1, root(Q(H)) is not None, root(D) is not None, *corners)


def verify_grid(u, v):
    rows = ((1+u, 1-u-v, 1+v), (1+v-u, 1, 1+u-v), (1-v, 1+u+v, 1-u))
    assert len({value for row in rows for value in row}) == 9
    assert all(value > 0 and root(value) is not None for row in rows for value in row)
    lines = (*rows, *zip(*rows), tuple(rows[i][i] for i in range(3)), tuple(rows[i][2-i] for i in range(3)))
    sums = tuple(sum(line) for line in lines)
    assert sums == (Q(3),) * 8
    print(f'WITNESS {u=} {v=} {rows=} {sums=}', flush=True)


def orbit():
    assert on_curve(P) and on_curve(T) and Z**2 + W**2 == 1
    assert root(1-Z) is not None and root(1+Z) is not None
    assert add(T, T, Z) == (1, 0)
    print('n shift distinct odd_x square_H square_D 1-u 1+u 1-v 1+v')
    point = None
    for n in range(1, 9):
        point = add(point, P, Z)
        for shift, representative in enumerate((point, add(point, T, Z))):
            assert on_curve(representative)
            x, y, tests = recover(representative)
            for two_torsion in TORSION:
                translated = add(representative, two_torsion, Z)
                assert on_curve(translated) and recover(translated) == (x, y, tests)
            print(n, shift, *(int(flag) for flag in tests))
            if (n, shift) == (1, 1):
                print(f'CONTROL first=({x.numerator},{int(y*x.denominator)},{x.denominator})')
                print(f'CONTROL normalized point={representative}')


if __name__ == '__main__':
    rank_and_torsion()
    orbit()
