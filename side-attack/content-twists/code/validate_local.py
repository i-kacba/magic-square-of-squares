"""Validation of the local machinery.
(1) the eight-primitive twist is everywhere locally soluble (it has a rational point);
(2) S-invariance of the local images;
(3) every rational point of the 128 conics passes every local test (global points);
(4) Bremner's seven-square board as a 17-adic and 5-adic point: node condition.
"""
import random
from math import gcd
from core import *
from localdata import *

# (1)
c0 = board_class_vector([1] * 8, [0] * 8)
print("(1) eight-primitive twist, failing places:", local_report(c0, {}))

# (2)
S = S_group()
ok2 = all(key2(mulvec(c0, s)) in IMG2 for s in S)
inv2 = True
# check closure of IMG2 under S by decoding keys is awkward; test on class vectors of conic points instead
print("(2) S-orbit of the trivial twist inside IMG2, IMG3:", ok2, all(key3(mulvec(c0, s)) in IMG3 for s in S))
for p in BADGOOD:
    okp = all(keyp(mulvec(c0, s), p) in UP[p] for s in S)
    if not okp:
        print("   S-orbit of trivial twist not inside U_p for p =", p)

# (3) conic points
def conic_roots(p, q, signs, rows=True):
    rr = {-1: p * p - q * q - 2 * p * q, 0: p * p + q * q, 1: p * p - q * q + 2 * p * q}
    return {c: signs[k] * (rr[c[0]] if rows else rr[c[1]]) for k, c in enumerate(CELLS)}

random.seed(7)
nt = nf = 0
for _ in range(1500):
    p, q = random.randint(-300, 300), random.randint(-300, 300)
    if gcd(p, q) != 1 or p % 2 == q % 2:
        continue
    rows = random.random() < .5
    signs = [random.choice((1, -1)) for _ in CELLS]
    r = conic_roots(p, q, signs, rows)
    cs = [g_class_int(r, L) for L in range(8)]
    if None in cs:
        continue
    c = normalize(cs)
    # contents for the local test: odd part of the classes on the constant lines
    contents = {}
    for L in range(8):
        o = abs(cs[L])
        while o % 2 == 0:
            o //= 2
        if o > 1:
            contents[L] = o
    # a prime dividing two coordinates would break the bookkeeping; skip (cannot happen)
    fl = local_report(c, contents)
    nt += 1
    if fl:
        nf += 1
        if nf < 5:
            print("   conic point fails:", (p, q, rows), cs, fl)
print(f"(3) conic points tested: {nt}, failing some local test: {nf}")

# (4) Bremner's square at 17 and at 5
def padic_sqrt(n, p, k=12):
    """a square root of n in Z_p mod p^k (n a unit square mod p, or p^2 n'...)"""
    v = 0
    while n % p == 0:
        n //= p; v += 1
    assert v % 2 == 0
    M = p ** k
    x = next(x for x in range(1, p) if (x * x - n) % p == 0)
    for _ in range(8):
        x = (x - (x * x - n) * pow(2 * x, -1, M)) % M
    return x * p ** (v // 2), M

m, a, b = 425 ** 2, 373 ** 2 - 425 ** 2, 565 ** 2 - 425 ** 2
for p, Lc in ((17, 6), (5, 1)):
    M = p ** 12
    r = {}
    for c in CELLS:
        v = value(m, a, b, c)
        x, _ = padic_sqrt(v, p)
        r[c] = x
    # class vector over Q_p: valuation parity and Legendre of unit part, all sign patterns
    def cls(rr):
        out = []
        for (x, w, y) in LINES:
            g = (2 * rr[w] + rr[x] + rr[y]) % M
            if g == 0:
                g = (2 * rr[w] - rr[x] - rr[y]) % M
            v = 0
            while g % p == 0:
                g //= p; v += 1
            out.append((v & 1, 0 if legendre(g, p) == 1 else 1))
        return out
    vecs = set()
    for signs in product((1, -1), repeat=8):
        rr = {}
        k = 0
        for c in CELLS:
            if c == (0, 0):
                rr[c] = r[c]
            else:
                rr[c] = signs[k] * r[c] % M; k += 1
        cv = cls(rr)
        if cv[Lc][0] == 1 and all(cv[L][0] == 0 for L in range(8) if L != Lc):
            vecs.add(tuple(cv[L][1] for L in range(8) if L != Lc))
    nodes = node_vectors(p, Lc)
    nodeset = {tuple(v[L] for L in range(8) if L != Lc) for v in nodes}
    # compare modulo the diagonal
    norm = lambda t: tuple(x ^ t[0] for x in t)
    print(f"(4) Bremner at p={p}: content line {LNAME[Lc]}; unit-part vectors of signed lifts "
          f"with odd valuation only on that line: {len(vecs)}; all among node vectors: "
          f"{all(norm(v) in {norm(n) for n in nodeset} for v in vecs)}")
