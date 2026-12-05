from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt, lcm
from pathlib import Path


ONE = (Q(1), Q(0))


def mul(u, v):
    a, b = u
    c, d = v
    return a * c - b * d, a * d + b * c


def norm_sq(z):
    return z[0] ** 2 + z[1] ** 2


def square_root(q):
    if q < 0:
        return None
    n, d = isqrt(q.numerator), isqrt(q.denominator)
    if n * n == q.numerator and d * d == q.denominator:
        return Q(n, d)
    return None


def phase_square_root(v):
    x, y = v
    assert norm_sq(v) == 1
    if x == -1:
        return Q(0), Q(1)
    a = square_root((1 + x) / 2)
    if a is None:
        return None
    u = a, y / (2 * a)
    assert norm_sq(u) == 1 and mul(u, u) == v
    return u


def lifted_roots(pairs):
    rs = [Q(1), *(r for pair in pairs for r in pair)]
    e = lcm(*(r.denominator for r in rs))
    integers = [int(e * r) for r in rs]
    assert [Q(r, e) for r in integers] == rs
    d = gcd(*integers)
    return [r // d for r in integers]


def check_completion(offsets, seed, signs):
    a, b, s = offsets
    assert 0 < a < b < s < 1 and s == a + b
    pairs = {d: (square_root(1 - d), square_root(1 + d)) for d in offsets}
    assert all(r is not None and r > 0 for pair in pairs.values() for r in pair)
    print(f'HOURGLASS n={seed} signs={signs} offsets={offsets} '
          f'roots={lifted_roots(pairs.values())}', flush=True)
    hits = 0
    for u, v, missing in ((a, b, b - a), (a, s, a + s), (b, s, b + s)):
        lo, hi = square_root(1 - missing), square_root(1 + missing)
        print(f'COMPLETION corners={(u, v)} missing={missing} '
              f'minus_square={lo is not None} plus_square={hi is not None}', flush=True)
        if lo is None or hi is None or not 0 < missing < 1 or missing in pairs:
            continue
        completion = {**pairs, missing: (lo, hi)}
        e, al, ah, bl, bh, sl, sh, dl, dh = lifted_roots(
            [completion[u], completion[v], completion[u + v], completion[v - u]])
        rs = [ah, sl, bh, dh, e, dl, bl, sh, al]
        values = [r * r for r in rs]
        lines = ((0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6), (1, 4, 7),
                 (2, 5, 8), (0, 4, 8), (2, 4, 6))
        assert min(rs) > 0 and len(set(rs)) == 9
        assert all(sum(values[i] for i in line) == 3 * e * e for line in lines)
        print(f'FULL WITNESS e={e} roots={rs}', flush=True)
        hits += 1
    return hits


def main():
    cases = zero = rational = nonsquare = degeneracies = triples = full = 0
    for n in range(2, 257):
        if Path('STOP').exists() or Path('witness/STOP').exists():
            raise SystemExit('STOP')
        h = n * n + 1
        seed_phase = Q(n * n - 1, h), Q(2 * n, h)
        p = mul(seed_phase, seed_phase)
        q = mul(mul(p, p), p)
        assert norm_sq(seed_phase) == 1 and norm_sq(p) == 1 and norm_sq(q) == 1
        for s, t in product((-1, 1), repeat=2):
            cases += 1
            d = 1 + s * p[0] + t * q[0], s * p[1] + t * q[1]
            norm = norm_sq(d)
            if norm == 0:
                zero += 1
                continue
            length = square_root(norm)
            if length is None:
                continue
            rational += 1
            v = d[0] / length, -d[1] / length
            if phase_square_root(v) is None:
                nonsquare += 1
                continue
            ds = [mul(v, z)[1] for z in (ONE, p, q)]
            assert ds[0] + s * ds[1] + t * ds[2] == 0
            a, b, c = sorted(map(abs, ds))
            if not (0 < a < b < c < 1):
                degeneracies += 1
                continue
            assert a + b == c
            triples += 1
            full += check_completion((a, b, c), n, (s, t))
    print(f'Gapped phases powers=(0,1,3) n=2..256 signs=(1,+-1,+-1) '
          f'cases={cases} zero_errors={zero} rational_lengths={rational} '
          f'non_square_rotations={nonsquare} degenerate_projections={degeneracies} '
          f'hourglasses={triples} full_witnesses={full}')


if __name__ == '__main__':
    main()
