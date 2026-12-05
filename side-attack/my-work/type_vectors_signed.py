# Same 2-adic type computation as type_vectors.py, but with the residues that POSITIVE roots must have
# on a board with eight primitive progressions: centre and corners are norms from Z[i] with all primes
# = 1 mod 4 (so = 1 mod 4); edge roots have all primes = +-1 mod 8 (so = +-1 mod 8).
from itertools import product
from collections import Counter
LINES = [((-1, 0), (0, 0), (1, 0)), ((0, -1), (0, 0), (0, 1)),
         ((-1, -1), (0, 0), (1, 1)), ((-1, 1), (0, 0), (1, -1)),
         ((-1, -1), (-1, 0), (-1, 1)), ((1, -1), (1, 0), (1, 1)),
         ((-1, -1), (0, -1), (1, -1)), ((-1, 1), (0, 1), (1, 1))]
CELLS = [(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1)]
IDX = {c: k for k, c in enumerate(CELLS)}
LIDX = [tuple(IDX[c] for c in L) for L in LINES]
def kind(c):
    i, j = c
    if (i, j) == (0, 0): return "centre"
    return "corner" if i * j == 0 else "edge"      # axis cells m+-a, m+-b are the corners of the magic layout
def allowed(c, r):
    return r % 4 == 1 if kind(c) != "edge" else r % 8 in (1, 7)
M = 64
sqr = {}
for r in range(1, M, 2):
    sqr.setdefault(r * r % M, set()).add(r % 32)
T = Counter(); pts = 0
for m in sqr:
    for a in range(0, M, 8):
        for b in range(0, M, 8):
            opts = []
            for c in CELLS:
                v = (m + c[0] * a + c[1] * b) % M
                rs = [r for r in sorted(sqr.get(v, ())) if allowed(c, r)]
                if not rs:
                    opts = None; break
                opts.append(rs)
            if opts is None:
                continue
            for roots in product(*opts):
                pat = 0; bad = False
                for k, (ix, iy, iz) in enumerate(LIDX):
                    g = (2 * roots[iy] + roots[ix] + roots[iz]) % 32
                    if g in (2, 18): pat |= 1 << k
                    elif g in (4, 16, 0): pass
                    else: bad = True; break
                if not bad:
                    T[pat] += 1; pts += 1
print("residue configurations passing all eight lines:", pts, " distinct type vectors:", len(T))
for v, n in sorted(T.items()):
    print("  ", format(v, "08b")[::-1], n)
