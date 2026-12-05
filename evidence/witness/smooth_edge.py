from fractions import Fraction as Q
from itertools import combinations
from math import isqrt, prod


def root(x):
    if x < 0:
        return None
    a, b = isqrt(x.numerator), isqrt(x.denominator)
    return Q(a, b) if a*a == x.numerator and b*b == x.denominator else None


def add(p, q):
    if p is None:
        return q
    if q is None:
        return p
    x, y = p
    u, v = q
    if x == u:
        if y == -v:
            return None
        slope = (3*x*x + 9804*x + 247401)/(2*y)
    else:
        slope = (v-y)/(u-x)
    z = slope*slope-4902-x-u
    return z, -y-slope*(z-x)


def forms(v):
    return (25+v, 25-v, 2*(26+v), 2*(26-v), 2*(74+v), 2*(74-v))


def main():
    q = Q(1309), Q(104720)
    p = add(q, q)
    assert p == (49, 4900) and add(p, p) == (625, -48100)
    current, half = None, None
    for n in range(1, 9):
        current, half = add(current, p), add(half, q)
        assert current == add(half, half)
        x, y = current
        paired = tuple(root(x+d) for d in (0, 51, 4851))
        assert all(r is not None for r in paired) and prod(paired)**2 == y*y
        t, w = half
        quartic = (5049-t)*(t+2499)*(t+99)*(t-49)
        assert quartic == (2*w)**2*(625-x)
        v = root(625-x)
        print(f'ORBIT n={n} X={x} V_squared={625-x} V={v}', flush=True)
        if v is None or v >= 25:
            continue
        r = tuple(root(s) for s in forms(v))
        print(f'FIELDS n={n} V={v} roots={r}', flush=True)
        if all(z is not None for z in r):
            vals = (Q(1), Q(1,25), Q(49,25), 1+v/25, 1-v/25,
                    1+(24+v)/50, 1-(24+v)/50, 1+(24-v)/50, 1-(24-v)/50)
            if len(set(vals)) == 9:
                grid = ((vals[5], vals[1], vals[7]), (vals[4], vals[0], vals[3]),
                        (vals[8], vals[2], vals[6]))
                sums = [sum(row) for row in grid] + [sum(col) for col in zip(*grid)]
                sums += [sum(grid[i][i] for i in range(3)), sum(grid[i][2-i] for i in range(3))]
                assert sums == [3]*8
                print(f'WITNESS n={n} V={v} grid={grid} sums={sums}', flush=True)
            else:
                print(f'COLLISION n={n} V={v}', flush=True)

    ends = (5049, -2499, -99, 49)
    primes = (2, 3, 5, 7, 11, 13, 17, 37)
    differences = [abs(a-b) for a,b in combinations(ends,2)]
    for d in differences:
        for p in primes:
            while d % p == 0:
                d //= p
        assert d == 1
    counts = []
    for p in primes:
        choices = [tuple(i for i in range(4) if mask & (1 << i)) for mask in range(16)]
        allowed = [s for s in choices if len(s) % 2 == 0
                   and len({ends[i] % p for i in s}) <= 1]
        counts.append(len(allowed))
        print(f'TWIST prime={p} masks={allowed}')
    print(f'TWISTS upper_bound={prod(counts)} counts={counts}')


if __name__ == '__main__':
    main()
