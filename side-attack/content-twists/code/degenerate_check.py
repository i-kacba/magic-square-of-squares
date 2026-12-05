"""Brute-force control of the classification of degenerate rational points of V.

Claim: a rational point of V (nine values m+ia+jb all rational squares) with two equal
entries or a zero entry has a=0 or b=0.  Proof: a zero entry forces two values of opposite
sign or a pair {s,2s} of nonzero squares (see REPORT); equal entries put (m,a,b) on one of the
eight collision lines a=0, b=0, a=+-b, a=+-2b, b=+-2a, and on the last six the values contain
four squares in arithmetic progression (Fermat-Euler), forcing a=b=0.
Here: every primitive integer (m,a,b) with 0 < m <= M on the collision lines and on the nine
cell lines is tested directly.
"""
import sys
from math import gcd, isqrt
from core import CELLS, value

M = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
sq = lambda n: n >= 0 and isqrt(n) ** 2 == n
found = []
lines = [(1, 1), (1, -1), (1, 2), (2, 1), (1, -2), (2, -1)]   # alpha*a = beta*b ... see below
for m in range(1, M + 1):
    for t in range(-2 * m, 2 * m + 1):
        # collision lines through (1:0:0): (a,b) proportional to (u,v) for these directions
        for (u, v) in [(0, 1), (1, 0), (1, 1), (1, -1), (2, 1), (1, 2), (2, -1), (1, -2)]:
            a, b = u * t, v * t
            if gcd(gcd(m, a), b) != 1:
                continue
            if all(sq(value(m, a, b, c)) for c in CELLS):
                found.append((m, a, b))
# cell lines m + i a + j b = 0 with m <= M (values must be >= 0)
for (i0, j0) in CELLS:
    for a in range(-M, M + 1):
        for b in ([] if (i0, j0) == (0, 0) else range(-M, M + 1)):
            m = -(i0 * a + j0 * b)
            if m <= 0 or m > M or gcd(gcd(m, a), b) != 1:
                continue
            if all(sq(value(m, a, b, c)) for c in CELLS):
                found.append((m, a, b))
found = sorted(set(found))
print(f"M={M}: degenerate rational points found: {len(found)}")
print("  not on a=0 or b=0:", [x for x in found if x[1] != 0 and x[2] != 0])
print("  sample on a=0/b=0:", found[:8])
