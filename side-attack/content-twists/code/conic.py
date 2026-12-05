"""Degenerate rational points on parallel-type content twists.

Every degenerate rational point of V lies on one of the 128 conics over b=0 (index rows
constant) or a=0 (index columns constant).  On the b=0 conics the roots are s_c * r_i with
(r_-1, r_0, r_1) = (p^2-q^2-2pq, p^2+q^2, p^2-q^2+2pq), gcd(p,q)=1, p+q odd.  The twist of such
a point has odd contents sf(r_i) on the rows and none elsewhere.  We search |p|,|q| <= N for
points whose three odd squarefree parts are 200-smooth, and match their twist classes (up to
the sign-shift group S, i.e. up to Q-isomorphism of twists) against the everywhere locally
soluble parallel-type classes of the census.
"""
import sys, csv, re
import numpy as np
from math import gcd
from core import *
from census import eps_forced

N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
SMALLP = [p for p in range(3, 200) if all(p % q for q in range(2, p))]

S = sorted(S_group())


def canon(c):
    return min(mulvec(c, s) for s in S)


# census targets: rows only (columns are the transpose)
targets = {}
for r in csv.DictReader(open("tables/census_els.tsv"), delimiter="\t"):
    if r["type"] != "par" or r["ELS"] != "1":
        continue
    lines = [LNAME.index(x) for x in re.findall(r"row-1|row0|row\+1|col-1|col0|col\+1|diag|anti", r["lines"])]
    ds = [int(x) for x in r["contents"].split(",")]
    if not all(L in (0, 1, 2) for L in lines):
        continue
    d = [1] * 8
    for L, x in zip(lines, ds):
        d[L] = x
    c = board_class_vector(d, eps_forced(d))
    targets.setdefault((d[0], d[1], d[2]), []).append((r["lines"], r["contents"], canon(c)))
print("ELS row-type census classes:", sum(len(v) for v in targets.values()),
      "distinct odd-content triples:", len(targets))


def odd_sf_smooth(arr):
    """odd squarefree part if arr = (odd 200-smooth squarefree)*(square)*(power of 2), else 0"""
    a = np.abs(arr).astype(np.int64)
    while True:
        m = (a % 2 == 0) & (a > 0)
        if not m.any():
            break
        a[m] //= 2
    sf = np.ones_like(a)
    for p in SMALLP:
        p2 = p * p
        while True:
            m = (a % p2 == 0) & (a > 0)
            if not m.any():
                break
            a[m] //= p2
        m = (a % p == 0) & (a > 0)
        sf[m] *= p
        a[m] //= p
    r = np.sqrt(a.astype(np.float64)).round().astype(np.int64)
    ok = (r * r == a)
    return np.where(ok, sf, 0)


found = {}
allpts = []
qs = np.arange(-N, N + 1, dtype=np.int64)
for p in range(0, N + 1):
    q = qs[(np.gcd(p, qs) == 1) & ((p + qs) % 2 == 1)]
    if len(q) == 0:
        continue
    rm = p * p - q * q - 2 * p * q
    r0 = p * p + q * q
    rp = p * p - q * q + 2 * p * q
    s1, s0, s2 = odd_sf_smooth(rm), odd_sf_smooth(r0), odd_sf_smooth(rp)
    good = (s1 > 0) & (s0 > 0) & (s2 > 0)
    for k in np.nonzero(good)[0]:
        trip = (int(s1[k]), int(s0[k]), int(s2[k]))
        nontriv = sum(x > 1 for x in trip)
        allpts.append((trip, p, int(q[k])))
        if trip in targets:
            # class of the point (all root signs +) on the b=0 conic
            rr = {-1: int(rm[k]), 0: int(r0[k]), 1: int(rp[k])}
            r = {c: rr[c[0]] for c in CELLS}
            v = class_vector_int(r)
            cv = canon(v)
            for (lines, cont, ct) in targets[trip]:
                if ct == cv:
                    found.setdefault((lines, cont), (p, int(q[k]), rr))

print(f"N={N}: conic points with 200-smooth odd square classes: {len(allpts)}")
from collections import Counter
print("by number of non-square rows:", Counter(sum(x > 1 for x in t) for t, _, _ in allpts))
tot = sum(len(v) for v in targets.values())
print(f"ELS row-type census classes with a conic point found: {len(found)} of {tot}")
with open("tables/conic_found.tsv", "w") as f:
    for k, (p, q, rr) in sorted(found.items()):
        f.write(f"{k[0]}\t{k[1]}\t{p}\t{q}\t{rr[-1]}\t{rr[0]}\t{rr[1]}\n")
with open(f"conic_missing_N{N}.tsv", "w") as f:  # not shipped
    for trip, lst in sorted(targets.items()):
        for (lines, cont, ct) in lst:
            if (lines, cont) not in found:
                f.write(f"{lines}\t{cont}\n")
