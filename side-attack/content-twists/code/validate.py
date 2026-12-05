"""Validation of the twist bookkeeping on known cases.

(a) the 8 dyadic types of eight-primitive boards each contain a
    signed trivial square;
(b) the sign-shift identities (flip one root -> classes times 2 on lines where it is an
    endpoint, times -1 where it is the midpoint) on conic points and on F_p points;
(c) the eight dyadic types are one S-orbit;
(d) Bremner's seven-square partial board: rational lines, contents, classes;
(e) the classes on the conics b=0 / a=0.
"""
import random
from itertools import product
from math import gcd, isqrt
from core import *

# (a) ------------------------------------------------------------------------------
types = set()
for bits in product((0, 1), repeat=4):
    corner = dict(zip([(-1, -1), (-1, 1), (1, -1), (1, 1)], bits))
    types.add(tuple(corner.get(x, 0) ^ corner.get(y, 0) for (x, w, y) in LINES))
types = sorted(types)
triv = {}
for signs in product((1, -1), repeat=8):
    r = {}
    k = 0
    for c in CELLS:
        if c == (0, 0):
            r[c] = 1
        else:
            r[c] = signs[k]; k += 1
    v = class_vector_int(r)
    if v is not None:
        triv.setdefault(v, tuple(r[c] for c in CELLS))
hit = [t for t in types if board_class_vector([1] * 8, t) in triv]
print("(a) eight-primitive types:", len(types), " carrying a signed trivial square:", len(hit))
assert len(hit) == 8

# (c) ------------------------------------------------------------------------------
S = S_group()
print("(c) |S| (sign-shift group modulo the diagonal) =", len(S))
orb = {mulvec(board_class_vector([1] * 8, types[0]), s) for s in S}
print("    all 8 types in one S-orbit:", all(board_class_vector([1] * 8, t) in orb for t in types))
print("    signed trivial squares form one S-orbit:", set(triv) <= orb and len(set(triv)) == len(orb))

# (b) on conic points -----------------------------------------------------------------
def conic_roots(p, q, signs, rows=True):
    rr = {-1: p * p - q * q - 2 * p * q, 0: p * p + q * q, 1: p * p - q * q + 2 * p * q}
    r = {}
    for k, c in enumerate(CELLS):
        r[c] = signs[k] * (rr[c[0]] if rows else rr[c[1]])
    return r

random.seed(1)
bad = 0
tests = 0
for _ in range(3000):
    p, q = random.randint(-60, 60), random.randint(-60, 60)
    if gcd(p, q) != 1 or (p % 2 == q % 2):
        continue
    signs = [random.choice((1, -1)) for _ in CELLS]
    r = conic_roots(p, q, signs, rows=random.random() < .5)
    v = class_vector_int(r)
    if v is None:
        continue
    c = random.choice(CELLS)
    r2 = dict(r); r2[c] = -r2[c]
    v2 = class_vector_int(r2)
    if v2 is None:
        continue
    tests += 1
    if v2 != mulvec(v, normalize(shift_of_cell(c))):
        bad += 1
print("(b) sign-shift identity on conic points:", tests, "tests,", bad, "failures")

# (b') on F_p points ----------------------------------------------------------------
def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1

def fp_test(p, ntest=400):
    sq = {}
    for x in range(1, p):
        sq.setdefault(x * x % p, x)
    nonres = next(x for x in range(2, p) if legendre(x, p) == -1)
    bad = tests = 0
    while tests < ntest:
        m, a, b = (random.randrange(p) for _ in range(3))
        vals = [(m + i * a + j * b) % p for (i, j) in CELLS]
        if 0 in vals:
            continue
        ch = {legendre(v, p) for v in vals}
        if len(ch) != 1:
            continue
        if ch == {-1}:
            vals = [v * nonres % p for v in vals]
        r = {c: sq[v] for c, v in zip(CELLS, vals)}
        def cls(r):
            out = []
            for (x, w, y) in LINES:
                g = (2 * r[w] + r[x] + r[y]) % p
                if g == 0:
                    g = (2 * r[w] - r[x] - r[y]) % p
                if g == 0:
                    return None
                out.append(0 if legendre(g, p) == 1 else 1)
            return tuple(o ^ out[L0] for o in out)
        v = cls(r)
        c = random.choice(CELLS)
        r2 = dict(r); r2[c] = (-r2[c]) % p
        v2 = cls(r2)
        if v is None or v2 is None:
            continue
        tests += 1
        sh = shift_of_cell(c)
        shb = [0 if legendre(s, p) == 1 else 1 for s in sh]
        shb = [s ^ shb[L0] for s in shb]
        if tuple(a ^ b for a, b in zip(v, shb)) != v2:
            bad += 1
    return tests, bad
for p in (7, 11, 13, 17, 19, 23, 29, 31, 41, 43):
    t, bd = fp_test(p)
    print(f"(b') F_{p}: {t} tests, {bd} failures")

# (d) Bremner's seven squares ---------------------------------------------------------
m, a, b = 425 ** 2, 373 ** 2 - 425 ** 2, 565 ** 2 - 425 ** 2
vals = {c: value(m, a, b, c) for c in CELLS}
print("(d) Bremner (m,a,b) =", (m, a, b), " non-square cells:",
      [c for c in CELLS if not is_square(vals[c])])
for L, (x, w, y) in enumerate(LINES):
    if all(is_square(vals[c]) for c in (x, w, y)):
        X, W, Y = (isqrt(vals[c]) for c in (x, w, y))
        d = gcd(gcd(X, W), Y)
        eps = int((X - Y) % 4 != 0)
        g = 2 * W + X + Y
        print(f"    {LNAME[L]:6s} roots {(X, W, Y)} content {d} sf(g)={sqfree(g)} "
              f"predicted d*2^eps={d * 2 ** eps}  f=2w-x-y={2 * W - X - Y}")

# (e) classes on the conics -----------------------------------------------------------
odd = lambda n: abs(n) // (2 if n % 2 == 0 else 1)
ok = True
for _ in range(2000):
    p, q = random.randint(-80, 80), random.randint(-80, 80)
    if gcd(p, q) != 1 or (p % 2 == q % 2):
        continue
    signs = [random.choice((1, -1)) for _ in CELLS]
    rows = random.random() < .5
    r = conic_roots(p, q, signs, rows)
    cs = [g_class_int(r, L) for L in range(8)]
    if None in cs:
        continue
    rr = {-1: p * p - q * q - 2 * p * q, 0: p * p + q * q, 1: p * p - q * q + 2 * p * q}
    par = [0, 1, 2] if rows else [3, 4, 5]
    for L in range(8):
        if L in par:
            k = (L - par[0]) - 1
            ok &= odd(cs[L]) == odd(sqfree(rr[k]))
        else:
            ok &= cs[L] in (1, -1, 2, -2)
print("(e) on conics: constant lines have class sf(root) (up to +-1,+-2), all others in {+-1,+-2}:", ok)
