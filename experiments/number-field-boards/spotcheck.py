# Second-reader spot check of the Q(sqrt3) examples (REPORT 4.5 and 6).
# Run: python3 spotcheck.py ../publish/data/quad/zeta12_family_boards.txt
#      (from this folder: python3 spotcheck.py data/quad/zeta12_family_boards.txt)
# Pure Python, exact arithmetic in Q(sqrt3) as pairs (a, b) = a + b*sqrt3 of Fractions.
# A board is (m, S, D); its cells are m + iS + jD, i, j in {-1, 0, 1}.
import sys
from fractions import Fraction as Fr
from math import isqrt

def mul(x, y): return (x[0]*y[0] + 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def add(x, y): return (x[0] + y[0], x[1] + y[1])
def sc(k, x): return (k*x[0], k*x[1])

def qsqrt(q):
    """rational square root of q >= 0, or None"""
    q = Fr(q)
    if q < 0: return None
    n, d = isqrt(q.numerator), isqrt(q.denominator)
    return Fr(n, d) if n*n == q.numerator and d*d == q.denominator else None

def sqrt3field(x):
    """a square root of x in Q(sqrt3), or None (exact).
    (c + d sqrt3)^2 = a + b sqrt3 forces a^2 - 3b^2 = (c^2 - 3d^2)^2 and c^2 = (a +- n)/2."""
    a, b = Fr(x[0]), Fr(x[1])
    n = qsqrt(a*a - 3*b*b)
    if n is None: return None
    for c2 in ((a + n)/2, (a - n)/2):
        c = qsqrt(c2)
        if c:
            r = (c, b/(2*c))
            if mul(r, r) == (a, b): return r
    if b == 0:
        d = qsqrt(a/3)
        if d is not None: return (0, d)
    return None

def cells(m, S, D):
    return {(i, j): add(m, add(sc(i, S), sc(j, D))) for i in (-1, 0, 1) for j in (-1, 0, 1)}

def emb(x, s): return float(x[0]) + s*float(x[1])*3**0.5

def report(name, m, S, D):
    c = cells(m, S, D)
    sq = {k: sqrt3field(v) is not None for k, v in c.items()}
    nons = [k for k in c if not sq[k]]
    distinct = len(set(c.values())) == 9
    pos = [all(emb(v, s) > 0 for v in c.values()) for s in (1, -1)]
    print(f"{name}: Q(sqrt3)-squares {sum(sq.values())}/9, non-square cells {nons}, "
          f"distinct {distinct}, all positive at sqrt3>0 / sqrt3<0: {pos}")
    return c, sq

# 1. The zeta12 hourglass identity.  zeta6 = zeta12^2 = (1 + sqrt(-3))/2 satisfies zeta6 = 1 + zeta6^2,
#    so v1 = Im(w^2 zeta6) = Im(w^2) + Im(w^2 zeta6^2) = v0 + v2 for every w (linearity of Im).
#    With z_k = w zeta12^k = a_k + i b_k (a_k, b_k in Q(sqrt3) when w = X + iY is rational),
#    |z_k|^2 = e^2 and e^2 +- Im(z_k^2) = e^2 +- 2 a_k b_k = (a_k +- b_k)^2.  Checked below exactly.
def hourglass(X, Y):
    e2 = X*X + Y*Y
    # complex numbers over Q(sqrt3): (re, im) with re, im in Q(sqrt3); zeta12 = (sqrt3/2, 1/2)
    def cmul(u, v): return (add(mul(u[0], v[0]), sc(-1, mul(u[1], v[1]))), add(mul(u[0], v[1]), mul(u[1], v[0])))
    z = ((Fr(X), Fr(0)), (Fr(Y), Fr(0)))
    zeta = ((Fr(0), Fr(1, 2)), (Fr(1, 2), Fr(0)))
    v = []
    for k in range(3):
        a, b = z
        assert add(mul(a, a), mul(b, b)) == (e2, 0)
        for s in (1, -1):   # e^2 +- 2ab == (a +- b)^2
            assert add((Fr(e2), Fr(0)), sc(2*s, mul(a, b))) == mul(add(a, sc(s, b)), add(a, sc(s, b)))
        v.append(sc(2, mul(a, b)))
        z = cmul(z, zeta)
    assert v[1] == add(v[0], v[2])
    return (Fr(e2), Fr(0)), v[1], sc(-1, v[2])

print("1. zeta12 hourglass boards (e^2, v1, -v2) from rational Pythagorean pairs:")
for X, Y in [(3, 4), (5, 12), (8, 15), (20, 21), (119, 120)]:
    m, S, D = hourglass(X, Y)
    report(f"   ({X},{Y},{isqrt(X*X+Y*Y)}) -> m={m[0]}, S={S[0]}{S[1]:+}r, D={D[0]}{D[1]:+}r", m, S, D)

# 2. The eight group-law boards (file: d m0 m1 S0 S1 D0 D1 tag, value = x0 + x1*sqrt3).
print("2. group-law boards over Q(sqrt3):")
for line in open(sys.argv[1] if len(sys.argv) > 1 else "data/quad/zeta12_family_boards.txt"):
    f = line.split()
    if not f: continue
    v = [int(t) for t in f[1:7]]
    m, S, D = (v[0], v[1]), (v[2], v[3]), (v[4], v[5])
    c, sq = report("   " + f[7], m, S, D)
    centre_sq = sqrt3field(m) is not None
    print(f"      centre is a Q(sqrt3)-square: {centre_sq}")

# 3. Galois-twisted boards (m, s*sqrt3, t*sqrt3).
print("3. twisted boards:")
for m, s, t in [(532, 130, 176), (11881588, 457470, 6156304)]:
    report(f"   ({m}, {s}r, {t}r)", (m, 0), (0, s), (0, t))
    print(f"      centre {m}: Q(sqrt3)-square {sqrt3field((m, 0)) is not None}; "
          f"m/4 = {m//4} with 4*{m//4} == m: {4*(m//4) == m}")
print("all asserts passed")
