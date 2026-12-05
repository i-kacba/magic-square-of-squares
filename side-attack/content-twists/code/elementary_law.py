"""Do the manuscript's elementary character laws imply the computed 2-3-inf law?
Unknowns: chi12 of the nine positive roots (F_2).  Equations:
  progression law (Manuscript sec. 1): chi12(x y w) = chi12(d_L) for each of the 8 progressions;
  sphere law (Manuscript sec. 1, Hurwitz order): chi12(X Y Z) = chi4(e) = 1 for the four outer
  physical rows/columns (primitive on a primitive board; e = 1 mod 4).
Eliminate the root characters and list the implied relations among the chi12(d_L)."""
import itertools
from core import CELLS, LINES, LNAME
idx = {c: k for k, c in enumerate(CELLS)}
phys = [((1, 0), (-1, -1), (0, 1)), ((0, -1), (1, 1), (-1, 0)),     # physical top, bottom rows
        ((1, 0), (-1, 1), (0, -1)), ((0, 1), (1, -1), (-1, 0))]     # physical left, right columns
eqs = []   # (root mask, d mask over 8 lines)
for L, cells in enumerate(LINES):
    eqs.append((sum(1 << idx[c] for c in cells), 1 << L))
for cells in phys:
    eqs.append((sum(1 << idx[c] for c in cells), 0))
# all combinations with zero root part give relations on the d's
rel = set()
for mask in range(1, 1 << len(eqs)):
    r = d = 0
    for k, (a, b) in enumerate(eqs):
        if (mask >> k) & 1:
            r ^= a; d ^= b
    if r == 0 and d:
        rel.add(d)
# reduce to a basis
basis = []
for x in sorted(rel):
    y = x
    for b in basis:
        y = min(y, y ^ b)
    if y:
        basis.append(y)
for b in basis:
    print("implied: product of chi12(d_L) over", [LNAME[L] for L in range(8) if (b >> L) & 1], "= 1")
