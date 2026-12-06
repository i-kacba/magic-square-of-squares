# Second-reader spot check of the aligned identity (X) and the foreign-prime examples (REPORT 2.3, 4.4, 5).
# Run: python3 spotcheck.py [RMAX]        (pure Python, exact integers/fractions; default RMAX = 80, about 1 s)
#
# Definitions (REPORT 2): cells m + iS + jD; row i (step D, middle M_i = m + iS) gives P_i = (M_i/D, .),
# column j (step S, middle N_j = m + jD) gives Q_j = (N_j/S, .), on C: n W^2 = X^3 - X with D/n, S/n squares.
# Taking n = D (allowed: X is unchanged when n changes by a square factor) avoids any factoring.
# Local mass: A_p = (n+(p) - n-(p)) log p / 4, n+- = pole order at p of X(P +- Q), so
#   sum_p |A_p| = (1/4) log( lcm(N+, N-) / gcd(N+, N-) ),  N+- = denominators of X(P +- Q).
# (X): for i = j, sum_p |A_p| = K_i = 1/2 log(|T| / gcd(T, prod_{k in K_i}(m + kD))) - [2|T] log 2,
#   T = (S - D)/gcd(S, D), K_0 = {-1, 1}, K_1 = {0, 1}, K_-1 = {-1, 0}.  As an integer identity:
#   lcm/gcd == (|T|/gcd)^2 / 16^[2|T].
import sys
from fractions import Fraction as Fr
from math import gcd, isqrt, log

def sqrt_exact(v):
    r = isqrt(v) if v >= 0 else -1
    return r if r >= 0 and r * r == v else None

def add(P, Q, n):
    """chord addition on n W^2 = X^3 - X (P != +-Q)"""
    (x1, w1), (x2, w2) = P, Q
    lam = (w2 - w1) / (x2 - x1)
    x3 = n * lam * lam - x1 - x2
    return (x3, lam * (x1 - x3) - w1)

def marks(m, S, D, i, j):
    row = [m + i * S + k * D for k in (-1, 0, 1)]
    col = [m + k * S + j * D for k in (-1, 0, 1)]
    yr = 1; yc = 1
    for v in row:
        r = sqrt_exact(v); assert r is not None, ("row not square", m, S, D, i)
        yr *= r
    for v in col:
        r = sqrt_exact(v); assert r is not None, ("column not square", m, S, D, j)
        yc *= r
    n = Fr(D)
    P = (Fr(row[1], D), Fr(yr, D * D))          # n W^2 = X^3 - X with n = D: W = y / D^2
    # for Q: n W^2 = (N/S)^3 - N/S = y'^2 / S^3, so W = y' / sqrt(n S^3) = y' / (S * sqrt(D S)); D S is a square
    rDS = sqrt_exact(D * S); assert rDS is not None
    Q = (Fr(col[1], S), Fr(yc, S * rDS))
    for X, W in (P, Q):
        assert n * W * W == X**3 - X
    return P, Q, n

def mass_ratio(P, Q, n):
    xp = add(P, Q, n)[0]; xm = add(P, (Q[0], -Q[1]), n)[0]
    Np, Nm = xp.denominator, xm.denominator
    return Np * Nm // gcd(Np, Nm) ** 2, Np, Nm

def X_identity(m, S, D, i):
    P, Q, n = marks(m, S, D, i, i)
    R, _, _ = mass_ratio(P, Q, n)
    T = (S - D) // gcd(S, D)
    prodK = {0: (m - D) * (m + D), 1: m * (m + D), -1: (m - D) * m}[i]
    q = abs(T) // gcd(T, prodK)
    lhs, rhs = 16 ** (T % 2 == 0) * R, q * q
    return lhs == rhs, R, T, q

# ---- 1. (X) on aligned five-square configurations built from two primitive square progressions
RMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 80
progs = []
for r in range(2, RMAX):
    for s in range(1, r):
        if gcd(r, s) == 1 and (r - s) % 2:
            a, b, c = abs(r*r - 2*r*s - s*s), r*r + s*s, r*r + 2*r*s - s*s
            progs.append((a, b, c, 4*r*s*(r*r - s*s)))      # a^2, b^2, c^2 with step d
tested = fails = skipped = nontrivial = 0
for x in range(len(progs)):
    for y in range(len(progs)):
        a1, b1, c1, d1 = progs[x]; a2, b2, c2, d2 = progs[y]
        if x == y or sqrt_exact(d1 * d2) is None: continue          # same squarefree class
        for i, (u1, u2) in ((-1, (a1, a2)), (0, (b1, b2)), (1, (c1, c2))):
            g = gcd(u1, u2); lam, mu = u2 // g, u1 // g             # crossing cell lam^2 u1^2 = mu^2 u2^2
            D, S = lam * lam * d1, mu * mu * d2
            m = lam * lam * b1 * b1 - i * S
            if S == D or gcd(gcd(m, S), D) != 1: skipped += 1; continue
            if m * S - (m + i * D) * D == 0: skipped += 1; continue  # X(P_i) = X(Q_i): no pairing
            ok, R, *_ = X_identity(m, S, D, i)
            tested += 1; fails += not ok; nontrivial += R > 1
print(f"1. (X) on {tested} primitive aligned configurations (progressions r < {RMAX}): {fails} failures; "
      f"{nontrivial} with nonzero mass ({skipped} skipped: non-primitive, S = D or X(P) = X(Q))")
for (m, S, D, i, note) in [(263700501149242921, 21781403961549960, 27358037903108640, -1, "bound almost attained, K = 9.585"),
                           (33237625, 117600, 31795224, -1, "largest K/L = 0.814, Q = -2P")]:
    ok, R, T, q = X_identity(m, S, D, i)
    Kx = 0.5 * log(q) - (log(2) if T % 2 == 0 else 0)      # q = |T| / gcd(T, prod)
    print(f"   ({m}, {S}, {D}), i={i} [{note}]: identity {ok}; K^x = {Kx:.4f}"
          f" vs 1/4 log(lcm/gcd) = {0.25*log(R):.4f}; K^x/L = {Kx/(0.5*log(m)):.3f}")
# check Q_-1 = -2 P_-1 on the class-6 example
P, Q, n = marks(33237625, 117600, 31795224, -1, -1)
lam = (3 * P[0]**2 - 1) / (2 * n * P[1]); x2 = n * lam * lam - 2 * P[0]
print(f"   class-6 example: X(2P) == X(Q): {x2 == Q[0]}")

# ---- 2. foreign primes
def cells(m, S, D): return [m + i * S + j * D for i in (-1, 0, 1) for j in (-1, 0, 1)]
def strip(R, Z):
    while True:
        g = gcd(R, Z)
        if g == 1: return R
        R //= g
def vp(x, p):
    v = 0
    while x % p == 0: x //= p; v += 1
    return v
def foreign_report(m, S, D, i, j, claimed_primes, claimed_delta=None):
    P, Q, n = marks(m, S, D, i, j)
    Delta = (m + i * S) * S - (m + j * D) * D
    R, Np, Nm = mass_ratio(P, Q, n)
    Z = 6 * D * S * (S - D) * (S + D)
    for c in cells(m, S, D): Z *= c
    F = strip(R, abs(Z))
    prod_claim = 1
    for p in claimed_primes: prod_claim *= p ** vp(F, p)
    signs = {p: (vp(Np, p), vp(Nm, p)) for p in claimed_primes}
    L = 0.5 * log(m)
    print(f"   ({m}, {S}, {D}), (i,j)=({i},{j}): Delta = {Delta}"
          + (f", equals the stated factorisation: {Delta == claimed_delta}" if claimed_delta else ""))
    print(f"      foreign part of lcm/gcd = {F}; equals product of the listed primes' powers: {F == prod_claim}; "
          f"listed primes divide no cell/D/S/S-+D: {all(z % p for p in claimed_primes for z in [D, S, S-D, S+D] + cells(m, S, D))}")
    print(f"      pole orders (n+, n-) per listed prime: {signs}; foreign mass / L = {0.25*log(F)/L:.3f}; "
          f"total finite mass / L = {0.25*log(R)/L:.3f}")
print("2. foreign-prime examples")
foreign_report(114689702425, 32414237856, 81962634600, -1, 1, [151, 239, 281, 421],
               -(2**3 * 3**2 * 7 * 11 * 31**2 * 769**2 * 151 * 239 * 281 * 421))
foreign_report(108113927325625, 6315454500264, 97448249078400, 1, -1, [23, 37, 43, 53, 59, 131, 211])

# ---- 3. control (425, 304, 104): non-aligned Delta_ij and the primes of cells and steps
m, S, D = 425, 304, 104
def factor(x):
    x = abs(x); f = {}; p = 2
    while p * p <= x:
        while x % p == 0: f[p] = f.get(p, 0) + 1; x //= p
        p += 1
    if x > 1: f[x] = f.get(x, 0) + 1
    return f
board_primes = set()
for z in cells(m, S, D) + [D, S, S - D, S + D]: board_primes |= set(factor(z))
print(f"3. control: primes of cells, D, S, S-+D: {sorted(board_primes)}")
foreign = set()
for i in (-1, 0, 1):
    for j in (-1, 0, 1):
        if i == j: continue
        Dl = (m + i * S) * S - (m + j * D) * D
        f = factor(Dl); foreign |= set(f) - board_primes
        print(f"   Delta({i},{j}) = {Dl} = {f}")
print(f"   foreign primes: {sorted(foreign)}; S - D = {S - D}, T = {(S - D)//gcd(S, D)}, "
      f"gcd(T, (m-D)(m+D)) = {gcd((S - D)//gcd(S, D), (m - D)*(m + D))}, (m-D)(m+D) = {m-D}*{m+D}")
