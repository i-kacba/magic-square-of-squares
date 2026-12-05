from itertools import combinations, combinations_with_replacement
from math import gcd, isqrt
from pathlib import Path
import sys

BASE = ((13, (3, 2), 3), (17, (1, 4), 3))
H = 13**3 * 17**3
MIN_CENTER_ROOT = 5 * 10**12
MIN_PRIME = 40001


def stop_if_requested():
    if Path('STOP').exists():
        raise SystemExit('STOP')


def mul(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def powers(z, n):
    result = [(1, 0)]
    for _ in range(n):
        result.append(mul(result[-1], z))
    return result


def squared_representations(factors):
    result = [(1, 0)]
    for p, pi, k in factors:
        assert pi[0] ** 2 + pi[1] ** 2 == p
        pi_powers = powers(pi, 4 * k)
        local = []
        for j in range(-k, k + 1):
            x, y = pi_powers[4 * abs(j)]
            s = p ** (2 * (k - abs(j)))
            local.append((s * x, s * (-y if j < 0 else y)))
        result = [mul(z, w) for z in result for w in local]
    return result


def split_prime(p):
    for y in range(2, isqrt(p) + 1, 2):
        x = isqrt(p - y * y)
        if x * x + y * y == p:
            return x, y
    raise ValueError(f'No Gaussian prime found for {p}')


def prime_power(n):
    if n < MIN_PRIME or n % 2 == 0:
        return None
    for p in range(3, isqrt(n) + 1, 2):
        if n % p:
            continue
        k = 0
        while n % p == 0:
            k += 1
            n //= p
        return (p, k) if n == 1 and p >= MIN_PRIME and p % 4 == 1 else None
    return (n, 1) if n % 4 == 1 else None


def square_root(n):
    r = isqrt(n)
    assert r * r == n
    return r


def check_center(p, k):
    e = H * p**k
    m = e * e
    gs = squared_representations((*BASE, (p, split_prime(p), k)))
    ds = sorted({abs(y) for _, y in gs if y})
    assert len(ds) == (7 * 7 * (2 * k + 1) - 1) // 2
    for d in ds:
        assert 0 < d < m
        square_root(m - d)
        square_root(m + d)
    known = set(ds)
    pairs = 0
    for a, b in combinations(ds, 2):
        pairs += 1
        if b == 2 * a or a + b not in known or b - a not in known:
            continue
        entries = [m + a, m - a - b, m + b, m - a + b, m, m + a - b,
                   m - b, m + a + b, m - a]
        assert len(set(entries)) == 9 and all(n > 0 for n in entries)
        lines = [(0, 1, 2), (3, 4, 5), (6, 7, 8), (0, 3, 6),
                 (1, 4, 7), (2, 5, 8), (0, 4, 8), (2, 4, 6)]
        assert all(sum(entries[i] for i in line) == 3 * m for line in lines)
        roots = [square_root(n) for n in entries]
        print(f'HIT e={e} p={p} k={k} a={a} b={b} roots={roots}', flush=True)
        raise SystemExit(10)
    return pairs


def inverse():
    us = squared_representations(BASE)
    us += [(-x, -y) for x, y in us]
    us = sorted(set(us))
    assert len(us) == 98
    assert all(x * x + y * y == H**4 for x, y in us)
    pairs = list(combinations_with_replacement(us, 2))
    candidates = set()
    tested = fourth_powers = 0

    def inspect(a, b, c, weight):
        nonlocal tested, fourth_powers
        tested += 1
        x = weight * a[0] + b[0] + c[0]
        y = weight * a[1] + b[1] + c[1]
        g = gcd(x, y)
        if not g:
            return
        norm = (x // g) ** 2 + (y // g) ** 2
        n = isqrt(isqrt(norm))
        if n**4 != norm or H * n < MIN_CENTER_ROOT:
            return
        fourth_powers += 1
        candidate = prime_power(n)
        if candidate is not None:
            candidates.add(candidate)

    for a, b, c in combinations_with_replacement(us, 3):
        if tested % 16384 == 0:
            stop_if_requested()
        inspect(a, b, c, 1)
    for a in us:
        stop_if_requested()
        for b, c in pairs:
            inspect(a, b, c, 2)
    checked_pairs = 0
    for p, k in sorted(candidates):
        stop_if_requested()
        checked_pairs += check_center(p, k)
    print(f'H33 inverse h={H} triples={tested} fourth_powers_above_floor={fourth_powers} '
          f'prime_powers={sorted(candidates)} pairs={checked_pairs} hits=0')


def direct(lo, hi):
    prime = bytearray(b'\x01') * hi
    prime[0] = prime[1] = 0
    for d in range(2, isqrt(hi - 1) + 1):
        if prime[d]:
            start = d * d
            prime[start:hi:d] = b'\x00' * ((hi - 1 - start) // d + 1)
    checked = pairs = 0
    first = last = None
    for p in range(lo + (1 - lo) % 4, hi, 4):
        if not prime[p] or p < MIN_PRIME or H * p < MIN_CENTER_ROOT:
            continue
        if checked % 32 == 0:
            stop_if_requested()
        pairs += check_center(p, 1)
        checked += 1
        if first is None:
            first = p
        last = p
    print(f'H33 direct h={H} p_range=[{lo},{hi}) k=1 centers={checked} '
          f'first_p={first} last_p={last} pairs={pairs} hits=0')


if sys.argv[1:] == ['inverse']:
    inverse()
elif len(sys.argv) == 4 and sys.argv[1] == 'direct':
    direct(int(sys.argv[2]), int(sys.argv[3]))
else:
    raise SystemExit('Usage: h33.py inverse | h33.py direct LO HI')
