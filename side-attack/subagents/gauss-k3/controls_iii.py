"""Rational controls for (iii): semi-magic squares of squares whose magic sum is a square or 3 times a square
(all ten tropes rational squares over Q, resp. Q(sqrt 3)), non-orthogonal (J != 0).
Reports the factorisation of J, the primes with odd exponent, and primes dividing both a root and J."""
import sys, json, os
from itertools import combinations
from lib import *
from reduction import search

def squares_with_sum(S):
    trip = [(x, y, z) for x in range(1, isqrt(S) + 1) for y in range(1, isqrt(S - x * x) + 1)
            for z in [isqrt(S - x * x - y * y)] if z >= 1 and x * x + y * y + z * z == S]
    out = []
    for r1, r2 in combinations(trip, 2):
        r3 = []
        for j in range(3):
            t = S - r1[j] ** 2 - r2[j] ** 2
            if t <= 0 or isqrt(t) ** 2 != t:
                break
            r3.append(isqrt(t))
        else:
            X = [list(r1), list(r2), r3]
            flat = [v for row in X for v in row]
            if len(set(flat)) == 9 and gcd(*flat) == 1 and tuple(r3) > r2:
                out.append(X)
    return out

smax = int(sys.argv[1]) if len(sys.argv) > 1 else 400
seen = set()
for kind, mult in (('S = s^2', 1), ('S = 3 s^2', 3)):
    n = 0
    for s in range(1, smax + 1):
        S = mult * s * s
        for X in squares_with_sum(S):
            A = [[v * v for v in r] for r in X]
            J = -D_of(A)
            if J == 0:
                continue
            key = (S, tuple(sorted(v for r in X for v in r)))
            if key in seen:
                continue
            seen.add(key)
            f = factor(J)
            odd = sorted(p for p, e in f.items() if e % 2 and p > 3)
            both = sorted(p for p in f if p > 3 and any(v % p == 0 for r in X for v in r))
            n += 1
            if n <= 6:
                print(f'{kind}: s={s} X={X} J={"-" if J < 0 else ""}{f}  odd primes>=5: {odd}  primes | gcd(J, roots): {both}')
    print(f'{kind}: {n} classes with J != 0 for s <= {smax}')
