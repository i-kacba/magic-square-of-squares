"""Shared helpers: semi-magic square -> six points over Q(sqrt D), local (p-adic) normal forms.

Conventions
  A      3x3 semi-magic matrix (ten tropes: S = line sum and the nine cells A[r][s]).
  D(A)   = (A00 A10 + A01 A11 - A02 A12)^2 - 4 A00 A10 A01 A11   (Igusa quartic);
           for a square of squares D = -J (J the Heron/Jarlskog expression of the parent notes).
  V      3x3 matrix over k = Q(sqrt D), first row and column 1, with V o Cof(V) = lam * A.
  points e1, e2, e3, v1, v2, v3 (columns of [I | V]); labels 0..5.
  cell (l,k)  <->  split { e_i, e_j, v_k | e_l, v_k', v_k'' }.
"""
from fractions import Fraction as Fr
from itertools import combinations, permutations
from math import isqrt, gcd


# ---------------------------------------------------------------- arithmetic helpers
def factor(n):
    n = abs(int(n)); f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1; n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def vp(n, p):
    n = int(n)
    if n == 0:
        return 10 ** 9
    v = 0
    while n % p == 0:
        n //= p; v += 1
    return v


def vpq(q, p):
    q = Fr(q)
    return vp(q.numerator, p) - vp(q.denominator, p)


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod_p(a, p):
    a %= p
    if a == 0:
        return 0
    assert legendre(a, p) == 1
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    return r


def sqrt_padic(a, p, N):
    """square root of the p-adic unit a modulo p^N (p odd)."""
    r = sqrt_mod_p(a, p)
    mod = p
    while mod < p ** N:
        mod = min(mod * mod, p ** N)
        r = (r - (r * r - a) * pow(2 * r, -1, mod)) % mod
    return r


# ---------------------------------------------------------------- Q(sqrt D)
class QD:
    """u + v*sqrt(D), u, v rational; D is a class attribute set by make_field."""
    __slots__ = ('u', 'v')
    D = None

    def __init__(self, u, v=0):
        self.u = Fr(u); self.v = Fr(v)

    def _c(self, o):
        return o if isinstance(o, QD) else type(self)(o)

    def __add__(self, o):
        o = self._c(o); return type(self)(self.u + o.u, self.v + o.v)
    __radd__ = __add__

    def __neg__(self):
        return type(self)(-self.u, -self.v)

    def __sub__(self, o):
        o = self._c(o); return type(self)(self.u - o.u, self.v - o.v)

    def __rsub__(self, o):
        return self._c(o) - self

    def __mul__(self, o):
        o = self._c(o)
        return type(self)(self.u * o.u + self.D * self.v * o.v, self.u * o.v + self.v * o.u)
    __rmul__ = __mul__

    def conj(self):
        return type(self)(self.u, -self.v)

    def norm(self):
        return self.u * self.u - self.D * self.v * self.v

    def inv(self):
        n = self.norm()
        return type(self)(self.u / n, -self.v / n)

    def __truediv__(self, o):
        o = self._c(o); return self * o.inv()

    def __rtruediv__(self, o):
        return self._c(o) * self.inv()

    def __eq__(self, o):
        o = self._c(o); return self.u == o.u and self.v == o.v

    def is_zero(self):
        return self.u == 0 and self.v == 0

    def __repr__(self):
        return f'({self.u} + {self.v}w)'


def make_field(D):
    return type('QD_%s' % abs(int(D)), (QD,), {'D': Fr(D), '__slots__': ()})


# ---------------------------------------------------------------- squares
def lucas(m, a, b):
    """3x3 magic square with centre m (all eight lines sum to 3m)."""
    return [[m - b, m + a + b, m - a], [m - a + b, m, m + a - b], [m + a, m - a - b, m + b]]


def D_of(A):
    return (A[0][0] * A[1][0] + A[0][1] * A[1][1] - A[0][2] * A[1][2]) ** 2 - 4 * A[0][0] * A[1][0] * A[0][1] * A[1][1]


def J_magic(m, a, b):
    return 3 * m ** 4 - 6 * (a * a + b * b) * m * m - (a * a - b * b) ** 2


def is_semimagic(A):
    S = sum(A[0])
    return all(sum(r) == S for r in A) and all(A[0][s] + A[1][s] + A[2][s] == S for s in range(3))


def cof(V):
    C = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            r = [k for k in range(3) if k != i]; c = [k for k in range(3) if k != j]
            val = V[r[0]][c[0]] * V[r[1]][c[1]] - V[r[0]][c[1]] * V[r[1]][c[0]]
            C[i][j] = val if (i + j) % 2 == 0 else -val
    return C


def det3(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def rat_sqrt(q):
    q = Fr(q)
    if q < 0:
        return None
    n, d = q.numerator, q.denominator
    rn, rd = isqrt(n), isqrt(d)
    return Fr(rn, rd) if rn * rn == n and rd * rd == d else None


def lift(A, sign=1):
    """V = [[1,1,1],[1,x,y],[1,z,w]] over Q(sqrt D) with V o Cof(V) = lam * A.  sign = +-1 picks the lift.
    Returns (K, V, lam) with K the field class."""
    A = [[Fr(v) for v in r] for r in A]
    assert is_semimagic(A)
    D = D_of(A)
    K = make_field(D)
    # x = alpha + beta*lam ;  x^2 + (lam*c - 1) x - lam*A11 = 0
    den = A[1][0] + A[2][0]
    alpha = -A[0][0] / den
    beta = -A[2][0] * A[0][2] / den
    c = A[0][2] - A[1][0]
    # (alpha + beta l)^2 + (l c - 1)(alpha + beta l) - l A11 = 0
    qa = beta * beta + c * beta
    qb = 2 * alpha * beta + c * alpha - beta - A[1][1]
    qc = alpha * alpha - alpha
    disc = qb * qb - 4 * qa * qc
    s = rat_sqrt(disc / D) if D != 0 else Fr(0)
    assert s is not None, 'discriminant is not D times a square'
    lam = (K(-qb) + K(0, sign * s)) / (2 * qa)
    x = alpha + beta * lam
    z = x + lam * A[0][2]
    y = x + lam * A[2][0]
    w = x + lam * (A[0][2] - A[1][0])
    one = K(1)
    V = [[one, one, one], [one, x, y], [one, z, w]]
    C = cof(V)
    for i in range(3):
        for j in range(3):
            assert V[i][j] * C[i][j] == lam * A[i][j], 'lift failed'
    return K, V, lam


def six_points(V, K):
    e = [[K(1), K(0), K(0)], [K(0), K(1), K(0)], [K(0), K(0), K(1)]]
    return e + [[V[i][j] for i in range(3)] for j in range(3)]


TRIPLES = list(combinations(range(6), 3))
SPLITS = [t for t in TRIPLES if 0 in t]          # ten splits, represented by the triple containing 0


def split_of_cell(l, k):
    """triple (containing label 0) of the split attached to cell (l,k)."""
    t = tuple(sorted([i for i in range(3) if i != l] + [3 + k]))
    comp = tuple(sorted(set(range(6)) - set(t)))
    return t if 0 in t else comp


# ---------------------------------------------------------------- local analysis at a split prime
class Local:
    """Embedding Q(sqrt D) -> Q_p for a prime p with D = p^(2e) * unit square.  Precision p^N."""

    def __init__(self, D, p, N=80, which=0):
        D = Fr(D)
        e2 = vpq(D, p)
        assert e2 % 2 == 0, 'p ramifies'
        self.p, self.N, self.e = p, N, e2 // 2
        unit = D / Fr(p) ** e2
        self.mod = p ** N
        u = unit.numerator * pow(unit.denominator, -1, self.mod) % self.mod
        assert legendre(u, p) == 1, 'p inert'
        r = sqrt_padic(u, p, N)
        self.r = r if which == 0 else self.mod - r      # sqrt(unit) mod p^N

    def val_unit(self, z):
        """z in Q(sqrt D) -> (valuation, unit mod p^(N-margin)) of its image in Q_p."""
        p = self.p
        d = (z.u.denominator * z.v.denominator) // gcd(z.u.denominator, z.v.denominator)
        U = int(z.u * d); W = int(z.v * d)
        # sqrt D = p^e * r
        if self.e >= 0:
            t = (U + W * p ** self.e * self.r) % self.mod
            shift = 0
        else:
            t = (U * p ** (-self.e) + W * self.r) % self.mod
            shift = self.e
        if t == 0:
            return (10 ** 9, 0)
        v = vp(t, p)
        M = p ** (self.N // 2)
        vd = vp(d, p)
        unit = (t // p ** v) % M * pow((d // p ** vd) % M, -1, M) % M
        return (v + shift - vd, unit)


def padic_vec(loc, vec):
    """vector over Q(sqrt D) -> primitive integer vector mod p^M (M = N//2)."""
    p = loc.p; M = loc.N // 2
    vu = [loc.val_unit(z) for z in vec]
    mn = min(v for v, _ in vu)
    assert mn < 10 ** 8
    return [(u * pow(p, v - mn, p ** M)) % p ** M if v < 10 ** 8 else 0 for v, u in vu]


def frame_transform(pts, frame, K):
    """projective map sending pts[frame] to e1,e2,e3,(1,1,1); returns transformed six points over K."""
    a, b, c, d = [pts[i] for i in frame]
    # solve la*a + lb*b + lc*c = d  (Cramer)
    den = det3(a, b, c)
    la = det3(d, b, c) / den; lb = det3(a, d, c) / den; lc = det3(a, b, d) / den
    cols = [[a[i] * la for i in range(3)], [b[i] * lb for i in range(3)], [c[i] * lc for i in range(3)]]
    # M = matrix with these columns; need M^{-1} x for every point
    def solve(x):
        return [det3(x, cols[1], cols[2]) / det3(*cols), det3(cols[0], x, cols[2]) / det3(*cols),
                det3(cols[0], cols[1], x) / det3(*cols)]
    return [solve(x) for x in pts]


def is_stable_mod_p(P, p):
    """P: six integer vectors (primitive).  stable: points distinct mod p, no four collinear mod p."""
    Q = [[c % p for c in v] for v in P]
    for i, j in combinations(range(6), 2):
        cr = [(Q[i][1] * Q[j][2] - Q[i][2] * Q[j][1]) % p, (Q[i][2] * Q[j][0] - Q[i][0] * Q[j][2]) % p,
              (Q[i][0] * Q[j][1] - Q[i][1] * Q[j][0]) % p]
        if cr == [0, 0, 0]:
            return False
    for quad in combinations(range(6), 4):
        if all(det3(Q[i], Q[j], Q[k]) % p == 0 for i, j, k in combinations(quad, 3)):
            return False
    return True


def stable_model(pts, K, loc):
    """Try all frames; return (P, vals) with P six primitive integer vectors mod p^M that are stable mod p
    and vals[triple] = p-adic valuation of the bracket; or None if no stable model exists (cusp)."""
    p = loc.p; M = loc.N // 2
    for frame in combinations(range(6), 4):
        if any(det3(pts[i], pts[j], pts[k]).is_zero() for i, j, k in combinations(frame, 3)):
            continue
        T = frame_transform(pts, frame, K)
        try:
            P = [padic_vec(loc, v) for v in T]
        except AssertionError:
            continue
        if is_stable_mod_p(P, p):
            vals = {}
            for t in TRIPLES:
                d = det3(P[t[0]], P[t[1]], P[t[2]]) % p ** M
                vals[t] = vp(d, p) if d else 10 ** 9
            return P, vals
    return None


def trace_six_lines(P, p):
    """sum over x in P^2(F_p) of chi(prod_i <P_i, x>):  #(double sextic)(F_p) - (p^2 + p + 1)."""
    import numpy as np
    chi = np.zeros(p, dtype=np.int64)
    for a in range(1, p):
        chi[a * a % p] = 1
    chi[1:][chi[1:] == 0] = -1
    Pm = [[c % p for c in v] for v in P]
    tot = 0
    xs = np.arange(p, dtype=np.int64)
    # affine chart z = 1
    X, Y = np.meshgrid(xs, xs, indexing='ij')
    prod = np.ones((p, p), dtype=np.int64)
    for v in Pm:
        prod = prod * ((v[0] * X + v[1] * Y + v[2]) % p) % p
    tot += int(chi[prod].sum())
    # line at infinity z = 0, y = 1
    prod = np.ones(p, dtype=np.int64)
    for v in Pm:
        prod = prod * ((v[0] * xs + v[1]) % p) % p
    tot += int(chi[prod].sum())
    # point (1:0:0)
    q = 1
    for v in Pm:
        q = q * v[0] % p
    tot += int(chi[q])
    return tot
