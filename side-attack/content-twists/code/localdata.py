"""Local images of the twist-class map, loaded from the C output (tables/), plus the node condition.

tables/goodprimes.txt = INCOMPLETE lines of `./localimg good 5 49152`;
tables/img2.txt = `./localimg padic 2 64 60`; tables/img3.txt = `./localimg padic 3 54 37`.

key conventions (same as localimg.c): lines other than L0 in the order 0,2,3,4,5,6,7;
odd p: 1 bit per line (good primes, unit classes); p=3: 2 bits (val, nonres);
p=2: 3 bits (val, -1, 5).  Every vector is normalised by its L0 field.
"""
import os
from core import *

HERE = os.path.dirname(os.path.abspath(__file__))
ORDER = [L for L in range(8) if L != L0]


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(a, p):
    """Tonelli-Shanks square root of a quadratic residue a mod an odd prime p."""
    a %= p
    if a == 0:
        return 0
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2; s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 0, t
        while t2 != 1:
            t2 = t2 * t2 % p; i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    assert r * r % p == a
    return r


def field2(c):
    v = 0
    while c % 2 == 0:
        c //= 2; v += 1
    u = c % 8
    return (v & 1) | (int(u in (3, 7)) << 1) | (int(u in (3, 5)) << 2)


def field3(c):
    v = 0
    while c % 3 == 0:
        c //= 3; v += 1
    return (v & 1) | (int(c % 3 == 2) << 1)


def key2(c):
    f = [field2(x) for x in c]
    k = 0
    for s, L in enumerate(ORDER):
        k |= (f[L] ^ f[L0]) << (3 * s)
    return k


def key3(c):
    f = [field3(x) for x in c]
    k = 0
    for s, L in enumerate(ORDER):
        k |= (f[L] ^ f[L0]) << (2 * s)
    return k


def keyp(c, p):
    """unit classes at a good prime p: 7-bit key"""
    b = [0 if legendre(x, p) == 1 else 1 for x in c]
    assert all(legendre(x, p) != 0 for x in c)
    k = 0
    for s, L in enumerate(ORDER):
        k |= (b[L] ^ b[L0]) << s
    return k


def load_img(fn):
    out = set()
    for line in open(os.path.join(HERE, fn)):
        out.add(int(line.split()[0], 16))
    return out


IMG2 = load_img(os.path.join("tables", "img2.txt"))
IMG3 = load_img(os.path.join("tables", "img3.txt"))

UP = {}       # p -> set of 7-bit keys attained (only primes where not all 128)
for line in open(os.path.join(HERE, "tables", "goodprimes.txt")):
    if line.startswith("INCOMPLETE"):
        parts = line.split()
        p = int(parts[1].split("=")[1])
        lst = line.split("seenlist:")[1].split()
        UP[p] = {int(x, 16) for x in lst}
BADGOOD = sorted(UP)


def node_vectors(p, L):
    """Legendre bit vectors (8 entries, entry L set to None) of g_L' at the F_p-rational nodes
    over the triple point of line L, all root signs.  Empty if the node is not F_p-rational."""
    # triple points (m,a,b)
    tp = {0: (1, 1, 0), 1: (0, 1, 0), 2: (-1, 1, 0), 3: (1, 0, 1), 4: (0, 0, 1), 5: (-1, 0, 1),
          6: (0, 1, -1), 7: (0, 1, 1)}[L]
    m, a, b = tp
    vals = {c: (m + c[0] * a + c[1] * b) % p for c in CELLS}
    assert all(vals[c] == 0 for c in LINES[L])
    ch = {legendre(v, p) for v in vals.values() if v}
    if len(ch) != 1:
        return []
    if ch == {-1}:
        nr = next(x for x in range(2, p) if legendre(x, p) == -1)
        vals = {c: v * nr % p for c, v in vals.items()}
    r0 = {c: sqrt_mod(v, p) for c, v in vals.items()}
    nz = [c for c in CELLS if r0[c]]
    out = set()
    for signs in product((1, -1), repeat=len(nz)):
        r = dict(r0)
        for s, c in zip(signs, nz):
            r[c] = s * r[c] % p
        vec = []
        okk = True
        for Lp, (x, w, y) in enumerate(LINES):
            if Lp == L:
                vec.append(None); continue
            g = (2 * r[w] + r[x] + r[y]) % p
            if g == 0:
                g = (2 * r[w] - r[x] - r[y]) % p
            if g == 0:
                okk = False; break
            vec.append(0 if legendre(g, p) == 1 else 1)
        if okk:
            out.add(tuple(vec))
    return sorted(out, key=str)


_nodecache = {}


def node_ok(c, p, L):
    """X_c(Q_p) nonempty for a class vector c with v_p odd exactly at line L (p odd >= 5)."""
    if (p, L) not in _nodecache:
        _nodecache[(p, L)] = node_vectors(p, L)
    nv = _nodecache[(p, L)]
    # unit parts (scaling every coordinate by p is a diagonal change when L = L0)
    def unit(x):
        while x % p == 0:
            x //= p
        return x
    cb = [None if Lp == L else (0 if legendre(unit(c[Lp]), p) == 1 else 1) for Lp in range(8)]
    for v in nv:
        diff = {v[Lp] ^ cb[Lp] for Lp in range(8) if Lp != L}
        if len(diff) == 1:
            return True
    return False


def local_report(c, contents):
    """contents: dict L -> squarefree d_L.  Returns list of failing places ([] = ELS)."""
    fails = []
    if key2(c) not in IMG2:
        fails.append("2")
    if key3(c) not in IMG3:
        fails.append("3")
    cp = {}
    for L, d in contents.items():
        q = 2
        n = d
        while n > 1:
            if n % q == 0:
                cp[q] = L
                n //= q
            q += 1
    for p in BADGOOD:
        if p in cp:
            continue
        if keyp(c, p) not in UP[p]:
            fails.append(str(p))
    for p, L in sorted(cp.items()):
        if not node_ok(c, p, L):
            fails.append(f"{p}*")
    return fails
