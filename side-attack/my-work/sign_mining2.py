# Reciprocity-obstruction mining on seven-square configurations.
# Population: centers e and offsets x < y with x, y, x+y in D(e)  (e^2 +- d both squares).
# For each of the three ways to read the triple as (a, b, a+b) / (a, b, a-b), the missing
# offset delta gives two target values t+- = e^2 +- delta that must both be squares.
# Every Jacobi symbol with a target on top is +1 on a genuine board, so a product of such
# symbols that equals -1 on EVERY configuration would be a proof of nonexistence.
import sys
from math import gcd, isqrt
from collections import defaultdict

EMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000

def jacobi(a, n):
    a %= n
    r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3:
            r = -r
        a %= n
    return r if n == 1 else 0

# offsets: e = k(p^2+q^2), end roots k|p^2-2pq-q^2|, k(p^2+2pq-q^2)
D = defaultdict(dict)   # e -> {d: (low_root, high_root)}
p = 2
while p * p < EMAX:
    for q in range(1, p):
        if (p - q) % 2 == 0 or gcd(p, q) != 1:
            continue
        e0 = p * p + q * q
        if e0 > EMAX:
            break
        lo0, hi0 = abs(p * p - 2 * p * q - q * q), p * p + 2 * p * q - q * q
        for k in range(1, EMAX // e0 + 1):
            e = k * e0
            lo, hi = k * lo0, k * hi0
            d = e * e - lo * lo
            if d > 0:
                D[e][d] = (lo, hi)
    p += 1

rows = []
names = None
SMALL = (5, 7, 11, 13)
npairs = 0
nsq = 0
ntrip = 0
MAXROWS = int(sys.argv[2]) if len(sys.argv) > 2 else 200000
if 425 in D:
    print("check D(425):", sorted(D[425]))
for e, offs in D.items():
    if len(offs) < 2 or len(rows) >= MAXROWS:
        continue
    ds = sorted(offs)
    S = set(ds)
    m = e * e
    for i, x in enumerate(ds):
        for y in ds[i + 1:]:
            lx, hx = offs[x]; ly, hy = offs[y]
            if gcd(gcd(gcd(e, lx), hx), gcd(ly, hy)) != 1:
                continue
            npairs += 1
            if x + y in S or y - x in S:
                ntrip += 1
            cells = [(0, e), (-x, lx), (x, hx), (-y, ly), (y, hy)]
            targets = [("s+", m + x + y), ("s-", m - x - y), ("d+", m + y - x), ("d-", m - y + x)]
            if targets[1][1] <= 0:
                continue
            if all(isqrt(t) ** 2 == t for _, t in targets):
                nsq += 1
            row = []; nm = []; ok = True
            for tn, t in targets:
                for ci, (o, r) in enumerate(cells):
                    j = jacobi(t, r) if r > 1 else 1
                    ok &= j != 0
                    row.append(j); nm.append("(%s|c%d)" % (tn, ci))
                for pr in SMALL:
                    j = jacobi(t, pr)
                    ok &= j != 0
                    row.append(j); nm.append("(%s|%d)" % (tn, pr))
            for a in range(4):
                for b in range(a + 1, 4):
                    j = jacobi(targets[a][1], targets[b][1])
                    ok &= j != 0
                    row.append(j); nm.append("(%s|%s)" % (targets[a][0], targets[b][0]))
            if ok:
                rows.append(row); names = nm
nsq_note = nsq
print("EMAX", EMAX, " centers with >=3 offsets:", sum(1 for v in D.values() if len(v) >= 3),
      " primitive pairs:", npairs, " pairs with x+y or y-x also in D:", ntrip, " usable rows:", len(rows), " full boards:", nsq)
if not rows:
    sys.exit()
nc = len(rows[0])
# column bitmasks over rows (bit = 1 when symbol is -1)
cols = [0] * nc
for ri, row in enumerate(rows):
    for ci, v in enumerate(row):
        if v == -1:
            cols[ci] |= 1 << ri
ones = (1 << len(rows)) - 1
# Gaussian elimination on columns, tracking combinations
basis = []   # (pivot_bit, vec, combo)
dep = []
for ci, v in enumerate(cols):
    combo = 1 << ci
    for pb, bv, bc in basis:
        if v >> pb & 1:
            v ^= bv; combo ^= bc
    if v:
        basis.append((v.bit_length() - 1, v, combo))
    else:
        dep.append(combo)
print("columns:", nc, " rank:", len(basis), " identities (always +1):", len(dep))
for c in dep[:12]:
    print("   +1 identity:", " * ".join(names[i] for i in range(nc) if c >> i & 1))
v, combo = ones, 0
for pb, bv, bc in basis:
    if v >> pb & 1:
        v ^= bv; combo ^= bc
if v == 0:
    print("!!! product constantly -1:", " * ".join(names[i] for i in range(nc) if combo >> i & 1))
else:
    print("no product of these symbols is constantly -1")
# marginal frequencies
for ci in range(nc):
    f = bin(cols[ci]).count("1") / len(rows)
    if f < 0.35 or f > 0.65:
        print("   biased column %-18s fraction(-1) = %.3f" % (names[ci], f))
