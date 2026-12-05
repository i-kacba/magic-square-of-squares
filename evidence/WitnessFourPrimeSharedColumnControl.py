"""Replay a rational fibre for the same signed layout as the prime search."""
from collections import Counter

from WitnessFourPrimeSharedColumn import ROWS, SIGNS, power, rb, recover


a = (2, 1)
p, q = power(a, 3), a
r, s = power(rb.star(a), 6), power(a, 14)
totals = Counter()
for z, w, grid, roots in recover(p, q, ROWS, SIGNS, totals):
    if (z, w) == (rb.fourth(r), rb.fourth(s)):
        assert min(grid) > 0 and len(set(grid)) == 3
        print("CONTROL SAME SIGNS", ROWS, SIGNS, z, w, dict(totals))
        break
else:
    raise AssertionError("The same-sign control did not recover both fourth powers.")
