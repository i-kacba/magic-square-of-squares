from collections import defaultdict
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations, product
from math import gcd, isqrt, prod
from operator import xor


BRANCHES = (5049, -2499, -99, 49)
CUBIC_BRANCHES = (0, -51, -4851)
BAD = (2, 3, 5, 7, 11, 13, 17, 37)
UNITS_2 = (1, 3, 5, 7)


def valuation(x, p):
    count = 0
    while x % p == 0:
        x //= p
        count += 1
    return count, x


def unit_code(x, p):
    return UNITS_2.index(x % 8) if p == 2 else int(pow(x % p, (p-1)//2, p) != 1)


def squareclass(x, p):
    n, u = valuation(x, p)
    return (n % 2)*(4 if p == 2 else 2) + unit_code(u, p)


def classes_mod(x, p, modulus):
    x %= modulus
    unit_count = 4 if p == 2 else 2
    if not x:
        return tuple(range(2*unit_count))
    v, u = valuation(x, p)
    parity = (v % 2)*unit_count
    if p == 2:
        known = min(8, modulus >> v)
        return tuple(parity + i for i, representative in enumerate(UNITS_2)
                     if (u-representative) % known == 0)
    return (parity + unit_code(u, p),)


def factors(m, n):
    return 5049*n-m, m+2499*n, m+99*n, m-49*n


def local_signatures(p, depth=None):
    roots = BRANCHES + CUBIC_BRANCHES
    separation = max(valuation(a-b, p)[0] for a, b in combinations(roots, 2))
    exponent = depth or separation + (3 if p == 2 else 1)
    modulus = p**exponent
    square_roots = defaultdict(list)
    for s in range(modulus):
        square_roots[s*s % modulus].append(s)
    unit_count = 4 if p == 2 else 2
    quadric, cubic, individuals = set(), set(), set()
    charts = [(t, 1) for t in range(modulus)]
    charts.extend((1, s) for s in range(0, modulus, p))
    for m, n in charts:
        quartic_classes = [classes_mod(f, p, modulus) for f in factors(m, n)]
        cubic_factors = (n, m, m+51*n, m+4851*n)
        cubic_classes = [classes_mod(f, p, modulus) for f in cubic_factors]
        assert depth is not None or sum(len(a)>1 for a in quartic_classes+cubic_classes) <= 1
        signatures = {tuple(c ^ u for c in row) for row in product(*quartic_classes)
                      if reduce(xor, row) == 0 for u in range(unit_count)}
        if not signatures:
            continue
        quadric |= signatures
        if not any(reduce(xor, row) == 0 for row in product(*cubic_classes)):
            continue
        cubic |= signatures
        a = m*m-247401*n*n
        b = (m+51*n)**2+244800*n*n
        c = (m+4851*n)**2-23284800*n*n
        for y in square_roots.get(prod(cubic_factors) % modulus, ()):
            tests = (y*(50*y+a), 2*y*(52*y+b), 2*y*(148*y+c))
            if all(value % modulus in square_roots for value in tests):
                individuals |= signatures
                break
    return modulus, quadric, cubic, individuals


def primes_through(limit):
    return [p for p in range(2, limit+1) if all(p % q for q in range(2, isqrt(p)+1))]


def profiles():
    choices = []
    for p in BAD:
        masks = []
        for mask in product((0, 1), repeat=4):
            if sum(mask) % 2 == 0 and len({r % p for r, k in zip(BRANCHES, mask) if k}) <= 1:
                masks.append(tuple(p if k else 1 for k in mask))
        choices.append(masks)
    return {tuple(map(prod, zip(*rows))) for rows in product(*choices)}


def sqrt_q(x):
    x = Q(x)
    if x < 0:
        return None
    m, n = isqrt(x.numerator), isqrt(x.denominator)
    return Q(m, n) if m*m == x.numerator and n*n == x.denominator else None


def squarefree_part(x):
    result = 1
    for p in BAD:
        n, x = valuation(x, p)
        if n % 2:
            result *= p
    assert isqrt(x)**2 == x
    return result


def examine(m, n):
    t = Q(m, n)
    y = sqrt_q(t*(t+51)*(t+4851))
    if not y:
        return ('no rational cubic ordinate',)
    v = sqrt_q(Q(prod(factors(m, n)), n**4)/(2*y)**2)
    if v is None or v >= 25:
        return ('outside finite edge', v)
    u = tuple(sqrt_q(s) for s in (25+v, 25-v, 2*(26+v), 2*(26-v), 2*(74+v), 2*(74-v)))
    if any(s is None for s in u):
        return ('failed individual lift', v, u)
    a, b = (24+v)/50, (24-v)/50
    grid = ((1+a, 1-a-b, 1+b), (1+b-a, Q(1), 1+a-b), (1-b, 1+a+b, 1-a))
    if len({s for row in grid for s in row}) != 9:
        return ('collision', v, u)
    lines = list(grid) + list(zip(*grid))
    lines += [[grid[i][i] for i in range(3)], [grid[i][2-i] for i in range(3)]]
    sums = tuple(map(sum, lines))
    assert sums == (Q(3),)*8 and all(s > 0 and sqrt_q(s) is not None for row in grid for s in row)
    print(f'WITNESS V={v} grid={grid} sums={sums}', flush=True)
    return ('witness', v, u)


def main():
    initial = profiles()
    assert len(initial) == 6912
    controls = {tuple(map(squarefree_part, factors(m, 1))): m for m in (1309, 189)}
    print(f'CONTROLS {controls}', flush=True)
    for twist, t in controls.items():
        assert twist in initial and examine(t, 1)[:2] == ('collision', 24)
    quadric, cubic, individual = (initial.copy() for _ in range(3))
    ordered = BAD + tuple(p for p in primes_through(1156) if p not in BAD)
    for p in ordered:
        mod, quad, cub, lift = local_signatures(p)
        before = (len(quadric), len(cubic), len(individual))
        quadric = {d for d in quadric if tuple(squareclass(z,p) for z in d) in quad}
        cubic = {d for d in cubic if tuple(squareclass(z,p) for z in d) in cub}
        individual = {d for d in individual if tuple(squareclass(z,p) for z in d) in lift}
        assert controls.keys() <= individual <= cubic <= quadric
        after = (len(quadric), len(cubic), len(individual))
        if before != after or p in BAD:
            print(f'SIEVE prime={p} modulus={mod} counts={after} signatures={len(quad),len(cub),len(lift)}', flush=True)
    print(f'COMPLETE primes={len(ordered)} quadric={len(quadric)} cubic={len(cubic)} individual={len(individual)}', flush=True)
    for d in sorted(individual):
        print(f'RETAIN {d}', flush=True)
    known = defaultdict(set)
    for d in sorted(individual):
        a, b, c, e = d
        for k0, k3 in product(range(1, 97), repeat=2):
            n, remainder = divmod(a*k0*k0+e*k3*k3, 5000)
            if remainder or not n:
                continue
            m = e*k3*k3+49*n
            if gcd(m, n) != 1:
                continue
            f = factors(m, n)
            if not all(value % s == 0 and isqrt(value//s)**2 == value//s for value,s in zip(f,d)):
                continue
            known[d].add(Q(m,n))
            print(f'RATIONAL tuple={d} T={Q(m,n)} status={examine(m,n)}', flush=True)
    print(f'SEARCH k0,k3<=96 known_classes={len(known)} known_points={sum(map(len,known.values()))}', flush=True)


if __name__ == '__main__':
    main()
