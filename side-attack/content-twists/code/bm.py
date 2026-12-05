"""Brauer-Manin pairing with the 28 Note-9 quaternion classes (d, t_eps) on a content twist.

The classes: for four cells, no three collinear, sum lambda_k x_k^2 = 0; t_eps = sum lambda_k
eps_k x_k (eps_1 = +1), d = sf(prod lambda_k) != 1 (28 four-cell sets, 224 coordinates).  They
are unramified on V; Note 9 reports (d,t)_q = 0 at primes q >= 5 on local boards.  For a twist
X_c the test asks for local points P_v in X_c(Q_v) (v = inf, 2, 3, and the content prime p0)
whose symbol vectors sum to zero.  Here this is evaluated, not assumed, at p0 (points near the
node), and assumed (Note 9, plus a check below on F_p0-smooth points) at the other q >= 5.

usage: bm.py p0 line     (line index 6 = diag)
"""
import sys, random, math, itertools
from core import *
from localdata import legendre, key2, key3, field2, field3, sqrt_mod

rng = random.Random(11)


def det3(p, q, r):
    return (q[0] * r[1] - q[1] * r[0]) - (p[0] * r[1] - p[1] * r[0]) + (p[0] * q[1] - p[1] * q[0])


QUADS = []
for Sx in itertools.combinations(range(9), 4):
    pts = [CELLS[k] for k in Sx]
    if any(det3(*tr) == 0 for tr in itertools.combinations(pts, 3)):
        continue
    lam = [det3(pts[1], pts[2], pts[3]), -det3(pts[0], pts[2], pts[3]),
           det3(pts[0], pts[1], pts[3]), -det3(pts[0], pts[1], pts[2])]
    g = math.gcd(math.gcd(lam[0], lam[1]), math.gcd(lam[2], lam[3]))
    lam = [l // g for l in lam]
    d = sqfree(lam[0] * lam[1] * lam[2] * lam[3])
    if d != 1:
        QUADS.append((Sx, lam, d))
EPS = [(1, e2, e3, e4) for e2 in (1, -1) for e3 in (1, -1) for e4 in (1, -1)]
assert len(QUADS) == 28, len(QUADS)


def hilbert_odd(p, d, v, u):
    dv = 0
    while d % p == 0:
        d //= p; dv += 1
    s = 1
    if dv & 1 and v & 1 and p % 4 == 3:
        s = -s
    if v & 1 and legendre(d, p) != 1:
        s = -s
    if dv & 1 and legendre(u, p) != 1:
        s = -s
    return s


def hilbert_two(d, v, u8):
    dv = 0
    while d % 2 == 0:
        d //= 2; dv += 1
    d8 = d % 8
    eps = lambda x: 1 if x in (3, 7) else 0
    om = lambda x: 1 if x in (3, 5) else 0
    e = eps(d8) * eps(u8) + dv * om(u8) + v * om(d8)
    return -1 if e & 1 else 1


def val_unit(x, p, M, prec):
    x %= M
    if x == 0:
        return None
    v = 0
    while x % p == 0:
        x //= p; v += 1
    if v > prec - 3:
        return None
    return v, x


def symvec(roots, place, M=None, prec=None):
    out = 0
    k = 0
    for Sx, lam, d in QUADS:
        xs = [roots[CELLS[i]] for i in Sx]
        for eps in EPS:
            t = sum(l * e * x for l, e, x in zip(lam, eps, xs))
            if place == 0:
                s = -1 if (d < 0 and t < 0) else 1
            elif place == 2:
                vu = val_unit(t, 2, M, prec)
                if vu is None:
                    return None
                s = hilbert_two(d, vu[0], vu[1] % 8)
            else:
                vu = val_unit(t, place, M, prec)
                if vu is None:
                    return None
                s = hilbert_odd(place, d, vu[0], vu[1])
            if s < 0:
                out |= 1 << k
            k += 1
    return out


def classfields(roots, p, M, prec):
    """per-line class of g_L in Q_p*/Q_p*^2 as (val parity, unit) for p odd or field2 for p=2"""
    out = []
    for (x, w, y) in LINES:
        g = (2 * roots[w] + roots[x] + roots[y]) % M
        if g == 0 or val_unit(g, p, M, prec) is None:
            g = (2 * roots[w] - roots[x] - roots[y]) % M
        vu = val_unit(g, p, M, prec)
        if vu is None:
            return None
        v, u = vu
        if p == 2:
            out.append((v & 1) | (int(u % 8 in (3, 7)) << 1) | (int(u % 8 in (3, 5)) << 2))
        else:
            out.append((v & 1) | ((0 if legendre(u, p) == 1 else 1) << 1))
    return tuple(f ^ out[L0] for f in out)


def target_fields(c, p):
    f = [field2(x) if p == 2 else ((0 if (sum(1 for _ in iter(lambda: 0, 1)) or True) else 0)) for x in c]
    return None


def fields_of_class(c, p):
    if p == 2:
        f = [field2(x) for x in c]
    else:
        f = []
        for x in c:
            v = 0
            while x % p == 0:
                x //= p; v += 1
            f.append((v & 1) | ((0 if legendre(x, p) == 1 else 1) << 1))
    return tuple(x ^ f[L0] for x in f)


def hensel_sqrt(n, p, K):
    """square root of n in Z_p modulo p^K (n a square in Q_p and integral), or None"""
    M = p ** K
    if n % M == 0:
        return 0
    v = 0
    while n % p == 0:
        n //= p; v += 1
    if v & 1:
        return None
    Kr = K - v // 2 + 2
    Mr = p ** Kr
    if p == 2:
        if n % 8 != 1:
            return None
        x = 1
        for kk in range(3, Kr + 2):          # lift bitwise
            if (x * x - n) % (1 << (kk + 1)) != 0:
                x += 1 << (kk - 1)
        x %= Mr
    else:
        if legendre(n, p) != 1:
            return None
        x = sqrt_mod(n % p, p)
        for _ in range(8):
            x = (x - (x * x - n) * pow(2 * x, -1, Mr)) % Mr
    return x * p ** (v // 2) % M


UNITS = {2: (1, 3, 5, 7), 3: (1, 2)}


def primitive_scalings(base, place, M):
    """root dicts of the primitive representative times each unit class (integral BM on the
    root cone: the global point is a primitive integer vector, so its p-adic component is a
    primitive Z_p-vector, determined only up to Z_p^* scaling)"""
    vs = []
    for x in base.values():
        if x % M:
            v = 0
            while x % place == 0:
                x //= place; v += 1
            vs.append(v)
    v0 = min(vs)
    prim = {c: (x // place ** v0) % M for c, x in base.items()}
    for u in UNITS.get(place, (1,)):
        yield {c: (u * x) % M for c, x in prim.items()}


def local_vectors(place, pts, K, want):
    """pts: iterable of (m,a,b) integers; returns set of symbol vectors of points of V(Q_p)
    with class fields == want (all 256 sign patterns)"""
    M = place ** K
    prec = K - 8
    out = set()
    npt = 0
    for (m, a, b) in pts:
        base = {}
        ok = True
        for c in CELLS:
            r = hensel_sqrt(value(m, a, b, c), place, K)
            if r is None:
                ok = False; break
            base[c] = r
        if not ok:
            continue
        npt += 1
        nz = [c for c in CELLS if c != (0, 0)]
        for pb in primitive_scalings(base, place, M):
            for signs in itertools.product((1, -1), repeat=8):
                roots = dict(pb)
                for s, c in zip(signs, nz):
                    roots[c] = (s * roots[c]) % M
                cf = classfields(roots, place, M, prec)
                if cf != want:
                    continue
                sv = symvec(roots, place, M, prec)
                if sv is not None:
                    out.add(sv)
    return out, npt


def near_trivial(p, n, K, emin, emax):
    """random points m = 1 mod p^?, a = p^alpha u, b = p^beta u' (p-adic, mod p^K)"""
    M = p ** K
    for _ in range(n):
        al, be = rng.randint(emin, emax), rng.randint(emin, emax)
        u, w = rng.randrange(M), rng.randrange(M)
        if u % p == 0 or w % p == 0:
            continue
        m = (1 + (8 if p == 2 else 3) * rng.randrange(M)) % M
        yield (m, p ** al * u % M, p ** be * w % M)


def box(B):
    for m in range(-B, B + 1):
        for a in range(-B, B + 1):
            for b in range(-B, B + 1):
                if math.gcd(math.gcd(m, a), b) == 1:
                    yield (m, a, b)


def real_vectors(n=600):
    out = set()
    for _ in range(n):
        u, v = rng.uniform(-1, 1), rng.uniform(-1, 1)
        if abs(u) + abs(v) >= 0.999:
            continue
        base = {c: math.sqrt(1 + c[0] * u + c[1] * v) for c in CELLS}
        nz = [c for c in CELLS if c != (0, 0)]
        for signs in itertools.product((1, -1), repeat=8):
            roots = dict(base)
            for s, c in zip(signs, nz):
                roots[c] = s * roots[c]
            gs = []
            for (x, w, y) in LINES:
                g = 2 * roots[w] + roots[x] + roots[y]
                if abs(g) < 1e-9:
                    g = 2 * roots[w] - roots[x] - roots[y]
                gs.append(g)
            if not all(g * gs[L0] > 0 for g in gs):     # positive twist: all relative classes > 0
                continue
            out.add(symvec(roots, 0))
    return out


def node_vectors_symbols(p0, L, want, npts=60, K=6):
    """local points of V(Q_p0) near the node of line L (L = diag here)"""
    assert L == 6
    M = p0 ** K
    prec = K - 2
    out = set()
    tried = 0
    while tried < npts:
        # (X,W,Y) on X^2+Y^2=2W^2 from (s,t); diagonal cells m-a-b, m, m+a+b = p0^2 (X^2, W^2, Y^2)
        s, t = rng.randint(-50, 50), rng.randint(-50, 50)
        if math.gcd(s, t) != 1 or (s + t) % 2 == 0:
            continue
        X, W, Y = s * s - t * t - 2 * s * t, s * s + t * t, s * s - t * t + 2 * s * t
        if X * W * Y % p0 == 0:
            continue
        a = rng.randint(1, 10 ** 6)
        if legendre(a, p0) != 1:
            continue
        m = p0 * p0 * W * W
        apb = p0 * p0 * (Y * Y - W * W)
        b = apb - a
        tried += 1
        base = {}
        ok = True
        for c in CELLS:
            r = hensel_sqrt(value(m, a, b, c), p0, K)
            if r is None:
                ok = False; break
            base[c] = r
        if not ok:
            continue
        nz = [c for c in CELLS if c != (0, 0)]
        for signs in itertools.product((1, -1), repeat=8):
            roots = dict(base)
            for sg, c in zip(signs, nz):
                roots[c] = (sg * roots[c]) % M
            cf = classfields(roots, p0, M, prec)
            if cf is None or cf != want:
                continue
            sv = symvec(roots, p0, M, prec)
            if sv is not None:
                out.add(sv)
    return out


if __name__ == "__main__":
    p0 = int(sys.argv[1]); L = int(sys.argv[2])
    d = [1] * 8; d[L] = p0
    from census import eps_forced
    c = board_class_vector(d, eps_forced(d))
    c0 = board_class_vector([1] * 8, [0] * 8)
    print("twist", c, " p0 mod 3 =", p0 % 3)
    Ainf = real_vectors()
    print("|A_inf| =", len(Ainf))
    A2, n2 = local_vectors(2, itertools.chain(near_trivial(2, 400, 120, 3, 12), box(20)), 120, fields_of_class(c, 2))
    print("|A_2| =", len(A2), "from", n2, "2-adic points")
    pts3 = list(itertools.chain(near_trivial(3, 300, 60, 1, 6), box(9)))
    A3c, n3 = local_vectors(3, pts3, 60, fields_of_class(c, 3))
    A30, _ = local_vectors(3, pts3, 60, fields_of_class(c0, 3))
    print("|A_3(c)| =", len(A3c), " |A_3(trivial)| =", len(A30), "from", n3, "3-adic points")
    Ap0 = node_vectors_symbols(p0, L, fields_of_class(c, p0))
    print("|A_p0| =", len(Ap0), "; zero vector in A_p0:", 0 in Ap0)
    B0 = {x ^ y for x in Ainf for y in A2}
    sol_triv = [v for v in A30 if v in B0]
    print("control, trivial twist: zero-sum (inf,2,3) combinations exist:", bool(sol_triv))
    sols = 0
    for v3 in A3c:
        for vp in Ap0:
            if (v3 ^ vp) in B0:
                sols += 1
    print(f"twist with content {p0} on {LNAME[L]}: zero-sum (inf,2,3,p0) combinations: {sols}"
          f" of {len(A3c) * len(Ap0)} (3,p0) pairs")
