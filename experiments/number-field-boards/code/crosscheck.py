"""Cross-checks of the exhaustive zoo against independent data.

1. Census (twist-census, exhaustive for centre m <= 3e7, positive boards): boards with >= 8 cells
   in {1, d} are exactly the control (425,104,304) and Bremner (180625,41496,138600).  Every such
   board has a class with >= 4 cells, so the tri mode covers it up to |entry| <= Ntri.
2. Six-square catalogue (integral-patterns/grids.tsv): every catalogue board with max entry <= Ntri
   must be in the zoo (six squares give a non-collinear triple of squares).
usage: python3 crosscheck.py zoo_canon.tsv sixcat.tsv Ntri
"""
import sys
sys.path.insert(0, __file__.rsplit('/', 1)[0])
from canon import canon, cells
from math import isqrt


def sf(n):
    s = -1 if n < 0 else 1
    n = abs(n); out = 1; p = 2
    while p * p * p <= n:
        e = 0
        while n % p == 0:
            n //= p; e += 1
        if e % 2:
            out *= p
        p += 1
    if n > 1:
        r = isqrt(n)
        if r * r != n:
            out *= n
    return s * out


zoo = {}
for line in open(sys.argv[1]):
    p = line.split()
    zoo[tuple(map(int, p[:3]))] = p
Ntri = int(sys.argv[3])
# 1. census criterion (iv) on positive members within range
hits = []
for c in zoo:
    v = cells(*c)
    if min(v) <= 0 or max(v) > Ntri:
        continue
    s = [sf(x) for x in v]
    nontriv = [x for x in s if x != 1]
    for d in set(nontriv) | {None}:
        if sum(1 for x in s if x == 1 or x == d) >= 8:
            hits.append((c, s)); break
print("criterion (iv) hits among positive zoo members with max entry <=", Ntri, ":")
for h in hits:
    print("  ", h)
# 2. catalogue inclusion
miss, tot = [], 0
for line in open(sys.argv[2]):
    p = line.split()
    m, a, b = int(p[0]), int(p[1]), int(p[2])
    c = canon(m, a, b)
    if max(abs(x) for x in cells(*c)) > Ntri:
        continue
    tot += 1
    if c not in zoo:
        miss.append(c)
print(f"six-square catalogue boards with max entry <= {Ntri}: {tot}; missing from zoo: {len(miss)}", miss[:5])
pos6 = [c for c in zoo if min(cells(*c)) > 0 and max(cells(*c)) <= Ntri and sum(1 for x in cells(*c) if x > 0 and isqrt(x) ** 2 == x) >= 6]
print(f"zoo members with >= 6 positive square entries (unscaled) and max entry <= {Ntri}: {len(pos6)}")
