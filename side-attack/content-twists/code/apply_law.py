"""Apply the 2-3-inf compatibility table (law.py) to: conic points (global points, must pass),
the census, and single-line contents by residue class mod 24."""
import sys, pickle, random, csv, re
from math import gcd
from collections import Counter, defaultdict
from core import *
from localdata import key2, key3, local_report
from census import eps_forced

from law import load_compat
compat = load_compat()
K2 = {k for k, _ in compat}
K3 = {k for _, k in compat}


def law_ok(c):
    k2, k3 = key2(c), key3(c)
    if k2 not in K2 or k3 not in K3:
        return None      # class not met in the sampled table
    return compat[(k2, k3)]


# 1. conic points: every one is a rational point, so the law must hold
rng = random.Random(9)
res = Counter()
for _ in range(4000):
    p, q = rng.randint(-400, 400), rng.randint(-400, 400)
    if gcd(p, q) != 1 or (p + q) % 2 == 0:
        continue
    rr = {-1: p * p - q * q - 2 * p * q, 0: p * p + q * q, 1: p * p - q * q + 2 * p * q}
    rows = rng.random() < .5
    signs = [rng.choice((1, -1)) for _ in CELLS]
    r = {c: s * (rr[c[0]] if rows else rr[c[1]]) for c, s in zip(CELLS, signs)}
    v = class_vector_int(r)
    if v is None:
        continue
    res[law_ok(v)] += 1
print("conic points (global points): law verdicts", dict(res))

# 2. census
cnt = Counter()
lst = defaultdict(list)
for r in csv.DictReader(open("tables/census_els.tsv"), delimiter="\t"):
    if r["ELS"] != "1":
        continue
    lines = [LNAME.index(x) for x in re.findall(r"row-1|row0|row\+1|col-1|col0|col\+1|diag|anti", r["lines"])]
    ds = [int(x) for x in r["contents"].split(",")]
    d = [1] * 8
    for L, x in zip(lines, ds):
        d[L] = x
    ok = law_ok(board_class_vector(d, eps_forced(d)))
    cnt[(r["lines"], ok)] += 1
    if ok is False:
        lst[r["lines"]].append(r["contents"])
print("ELS census twists by law verdict:")
for k in sorted(cnt, key=str):
    print("  ", k, cnt[k])
for k, v in lst.items():
    print("  obstructed", k, v[:12], "..." if len(v) > 12 else "")

# 3. single line, content residue classes mod 24 (one prime-like content d)
print("single non-primitive line, content d mod 24 -> law verdict:")
for L in range(8):
    out = []
    for r24 in range(1, 24, 2):
        if r24 % 3 == 0:
            continue
        if L in CENTRAL and r24 % 4 != 1:
            continue
        if L in DIAGS and r24 % 8 != 1:
            continue
        if L in OUTER and r24 % 8 not in (1, 7):
            continue
        # representative content with this residue (the law sees only d mod 24 here)
        dd = next(x for x in range(r24 + 24 * 5, 10 ** 6, 24) if all(x % p for p in range(2, int(x ** .5) + 1)))
        d = [1] * 8; d[L] = dd
        out.append((r24, law_ok(board_class_vector(d, eps_forced(d)))))
    print(f"   {LNAME[L]:6s}", out)
