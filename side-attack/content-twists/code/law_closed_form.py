"""Closed form of the tangent-symbol law on content residues.

The twist class at 2 and 3 depends only on d_L mod 8, d_L mod 3 and the forced bits (d mod 4),
so letting every content run over its admissible residues mod 24 covers every case.  For each
pattern that is locally soluble at 2 and 3, compare the compatibility table (law.py) with

    chi12(prod_rows d) = chi12(prod_cols d) = chi12(d_diag) = chi12(d_anti).
"""
import itertools
from collections import Counter
from core import *
from localdata import key2, key3
from census import eps_forced
from law import load_compat

compat = load_compat()
K2 = {k for k, _ in compat}
K3 = {k for _, k in compat}
adm = {}
for L in range(8):
    if L in CENTRAL:
        adm[L] = [1, 5, 13, 17]
    elif L in DIAGS:
        adm[L] = [1, 17]
    else:
        adm[L] = [1, 7, 17, 23]


def chi12(n):
    n %= 12
    return 1 if n in (1, 11) else -1     # chi3 * chi4


tally = Counter()
rowcol = Counter()
for res in itertools.product(*[adm[L] for L in range(8)]):
    d = list(res)
    c = board_class_vector(d, eps_forced(d))
    k2, k3 = key2(c), key3(c)
    if k2 not in K2 or k3 not in K3:
        tally["not locally soluble at 2 or 3"] += 1
        continue
    rows = chi12(d[0] * d[1] * d[2])
    cols = chi12(d[3] * d[4] * d[5])
    rowcol[rows == cols] += 1
    closed = rows == cols == chi12(d[6]) == chi12(d[7])
    tally[("table", compat[(k2, k3)], "closed form", closed)] += 1
print("residue patterns:", dict(tally))
print("rows = cols on every pattern locally soluble at 2 and 3:", dict(rowcol))
agree = all(k[1] == k[3] for k in tally if isinstance(k, tuple))
print("compatibility table == closed form on all such patterns:", agree)
