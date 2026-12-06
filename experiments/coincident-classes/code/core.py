# Core exact arithmetic for the cross-axis pairings of coincident step classes.
# Run under sage -python (uses sage.all.factor for integer factorisation only).
#
# Conventions (squares/THEOREM.md of effective-heights-lean):
#   cells m + i*S + j*D, i,j in {-1,0,1}; row i = cells with fixed i (step D, middle M_i = m+iS),
#   column j = cells with fixed j (step S, middle N_j = m+jD).
#   P_i = (M_i, prod of roots of row i) on E_D, Q_j = (N_j, prod of roots of column j) on E_S.
#   If sf(D) = sf(S) = n, write D = n d^2, S = n s^2; all six marks live on
#       C_n : n W^2 = X^3 - X,  X = x/D (rows) or x/S (columns),  W = y/(n^2 d^3) or y/(n^2 s^3),
#   which is E_n : y^2 = x^3 - n^2 x via (x, y) = (n X, n^2 W).
#   hhat ~ h(x)/2, <P,P> = hhat(P).  For a double R:  hhat(R) = h(X(R))/2 + xi(R).
#   2<P,Q> = sum_v A_v + (xi(P+Q) - xi(P-Q))/2,  A_v = (1/4) log(max(1,|X(P+Q)|_v)/max(1,|X(P-Q)|_v)).
from fractions import Fraction as F
from math import gcd, isqrt, log
import sys
sys.set_int_max_str_digits(0)

_fcache = {}
def factor(n):
    n = abs(int(n))
    if n in _fcache: return _fcache[n]
    if n <= 1: return {}
    from sage.all import factor as sfactor
    f = {int(p): int(e) for p, e in sfactor(n)}
    if len(_fcache) < 200000: _fcache[n] = f
    return f

def vp(n, p):
    n = abs(int(n))
    if n == 0: return 10**9
    k = 0
    while n % p == 0: n //= p; k += 1
    return k

def vpq(q, p): return vp(q.numerator, p) - vp(q.denominator, p)

def sqfree(n):
    """(core, root) with |n| = core * root^2, core squarefree."""
    f = factor(n); a = 1; b = 1
    for p, e in f.items():
        a *= p ** (e % 2); b *= p ** (e // 2)
    return a, b

def issq(n): return n >= 0 and isqrt(n) ** 2 == n

def cell(m, S, D, i, j): return m + i * S + j * D

def add(P, Q, n):
    """Chord addition on n W^2 = X^3 - X (affine points, X1 != X2)."""
    (x1, w1), (x2, w2) = P, Q
    lam = (w2 - w1) / (x2 - x1)
    x3 = n * lam * lam - x1 - x2
    w3 = lam * (x1 - x3) - w1
    return (x3, w3)

def neg(P): return (P[0], -P[1])

def logabs(q):
    q = abs(q)
    if q == 0: return float('-inf')
    def lg(z):
        b = z.bit_length()
        if b < 1000: return log(z)
        return log(z >> (b - 900)) + (b - 900) * log(2)
    return lg(q.numerator) - lg(q.denominator)

def xi(X, iters=40):
    """xi(R) = sum_l 4^{-l-1} log(1 + w_l^2), w_l = min(|X_l|, 1/|X_l|), X_{l+1} = (X^2+1)^2/(4X(X^2-1)).
    Floating point is adequate: the series converges geometrically and the summands are bounded."""
    x = float(X) if abs(X) < 10**300 else float('inf')
    s = 0.0
    for l in range(iters):
        if x == float('inf') or x != x: break
        w = min(abs(x), 1 / abs(x)) if x != 0 else 0.0
        s += 4.0 ** (-l - 1) * log(1 + w * w)
        if x in (0.0, 1.0, -1.0): break
        try:
            x = (x * x + 1) ** 2 / (4 * x * (x * x - 1))
        except (ZeroDivisionError, OverflowError):
            break
    return s

class Config:
    """A rational configuration (m,S,D) with a list of full rows and full columns (all integers)."""
    def __init__(self, m, S, D, tag=''):
        self.m, self.S, self.D, self.tag = int(m), int(S), int(D), tag
        self.n, self.d = sqfree(D)
        nS, self.s = sqfree(S)
        self.coincident = (nS == self.n) and D > 0 and S > 0
        self.sqcells = {(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1) if issq(cell(m, S, D, i, j))}
        self.rows = [i for i in (-1, 0, 1) if all((i, j) in self.sqcells for j in (-1, 0, 1))]
        self.cols = [j for j in (-1, 0, 1) if all((i, j) in self.sqcells for i in (-1, 0, 1))]
        self.positive = m > S + D and S > 0 and D > 0

    def P(self, i):
        m, S, D, n, d = self.m, self.S, self.D, self.n, self.d
        y = 1
        for j in (-1, 0, 1): y *= isqrt(cell(m, S, D, i, j))
        return (F(m + i * S, D), F(y, n * n * d ** 3))

    def Q(self, j):
        m, S, D, n, s = self.m, self.S, self.D, self.n, self.s
        y = 1
        for i in (-1, 0, 1): y *= isqrt(cell(m, S, D, i, j))
        return (F(m + j * D, S), F(y, n * n * s ** 3))

    def marks(self):
        out = {}
        for i in self.rows: out['P%+d' % i] = self.P(i)
        for j in self.cols: out['Q%+d' % j] = self.Q(j)
        return out

def oncurve(R, n): return n * R[1] ** 2 == R[0] ** 3 - R[0]

def local_data(A, B, n, extra_primes=()):
    """Exact local data of the pair (A,B) on n W^2 = X^3 - X.
    Returns dict: Xp, Xm (abscissae of A+B, A-B), per-prime (n_plus, n_minus), A_inf, xi terms."""
    Xp = add(A, B, n)[0]
    Xm = add(A, neg(B), n)[0]
    delta = A[0] - B[0]
    primes = set(factor(delta.numerator)) | set(factor(delta.denominator)) | set(factor(n)) | {2}
    primes |= set(extra_primes)
    # every pole of X(A+-B) must lie over these primes: check by dividing out
    for den in (Xp.denominator, Xm.denominator):
        g = den
        for p in primes:
            while g % p == 0: g //= p
        if g != 1:
            for p in factor(g): primes.add(p)
    loc = {}
    for p in sorted(primes):
        npl = max(0, -vpq(Xp, p)); nmi = max(0, -vpq(Xm, p))
        if npl or nmi: loc[p] = (npl, nmi)
    Ainf = 0.25 * (max(0.0, logabs(Xp)) - max(0.0, logabs(Xm)))
    return dict(Xp=Xp, Xm=Xm, delta=delta, loc=loc, Ainf=Ainf, xip=xi(Xp), xim=xi(Xm))

def pairing_from_local(ld):
    """2<A,B> from the exact local decomposition."""
    s = sum(0.25 * (a - b) * log(p) for p, (a, b) in ld['loc'].items())
    return s + ld['Ainf'] + (ld['xip'] - ld['xim']) / 2
