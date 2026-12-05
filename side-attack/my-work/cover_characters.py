# Over F_p (p = 1 mod 8, so sign choices of roots do not change square classes),
# test whether the seven characters chi(g_L * g_L0) on V(F_p) are independent,
# where g_L = 2y + x + z for the eight three-term progressions (x^2, y^2, z^2) of a board.
import sys
from collections import Counter
p = int(sys.argv[1]) if len(sys.argv) > 1 else 1009
assert p % 8 == 1
sq = {}
for r in range(1, p):
    sq.setdefault(r * r % p, r)
def chi(v):
    v %= p
    return 0 if v == 0 else (1 if v in sq else -1)
cells = [(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1)]
lines = [[(-1, 0), (0, 0), (1, 0)], [(0, -1), (0, 0), (0, 1)],
         [(-1, -1), (0, 0), (1, 1)], [(-1, 1), (0, 0), (1, -1)],
         [(-1, -1), (-1, 0), (-1, 1)], [(1, -1), (1, 0), (1, 1)],
         [(-1, -1), (0, -1), (1, -1)], [(-1, 1), (0, 1), (1, 1)]]
pats = Counter(); boards = 0; m = 1
for a in range(1, p):
    for b in range(1, p):
        if a == b or a + b == p:
            continue
        root = {}
        ok = True
        for (i, j) in cells:
            v = (m + i * a + j * b) % p
            if v not in sq:
                ok = False; break
            root[(i, j)] = sq[v]
        if not ok:
            continue
        g = [(2 * root[L[1]] + root[L[0]] + root[L[2]]) % p for L in lines]
        if 0 in g:
            continue
        boards += 1
        pats[tuple(chi(g[k] * g[0]) for k in range(1, 8))] += 1
print("p =", p, " boards over F_p:", boards, " distinct sign patterns of the 7 characters:", len(pats), "of 128")
print(" min/max multiplicity:", min(pats.values()), max(pats.values()))
