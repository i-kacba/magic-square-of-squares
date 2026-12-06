# Second-reader spot check of the E_4896 family (REPORT 4.1).
# Run: python3 spotcheck.py        (pure Python, exact integers/fractions, a few seconds)
#
# Definitions used (REPORT 2): cells m + iS + jD; D-line i has middle M_i = m + iS;
# K_D = 1/2 log(D / lcm_i gcd(M_i, D)); L = log e with m = e^2.
# Family (REPORT 4.1): P = (145^2, 127*145*161) on y^2 = x^3 - 4896^2 x, x([q]P) = a^2/b^2,
# e = 145 b, m = 145^2 b^2, D = 4896 b^2, S = a^2 - 145^2 b^2.
from fractions import Fraction as F
from math import gcd, isqrt, log
import sys
sys.set_int_max_str_digits(0)

N = 4896
A = -N * N  # curve y^2 = x^3 + A x

def add(P, Q):
    if P is None: return Q
    if Q is None: return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        if y1 + y2 == 0: return None
        lam = (3 * x1 * x1 + A) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    return (x3, lam * (x1 - x3) - y1)

def sq(n): return n >= 0 and isqrt(n) ** 2 == n
def lcm(a, b): return a * b // gcd(a, b)
def ilog(n): return log(n) if n.bit_length() < 1000 else (n.bit_length() - 900) * log(2) + log(n >> (n.bit_length() - 900))

P = (F(145 ** 2), F(127 * 145 * 161))
assert P[1] ** 2 == P[0] ** 3 + A * P[0]
assert sq(145**2 - N) and sq(145**2 + N)          # P is a rational double: 127^2, 145^2, 161^2

Q = P
rows = {}
for q in range(2, 26):
    Q = add(Q, P)
    x = Q[0]
    a2, b2 = x.numerator, x.denominator
    assert sq(a2) and sq(b2)
    a, b = isqrt(a2), isqrt(b2)
    m, D, S = 145**2 * b2, N * b2, a2 - 145**2 * b2
    cells = [m + i * S + j * D for i in (-1, 0, 1) for j in (-1, 0, 1)]
    nsq = sum(sq(c) for c in cells)
    rows_sq = [all(sq(m + i * S + j * D) for j in (-1, 0, 1)) for i in (-1, 0, 1)]
    l = 1
    for i in (-1, 0, 1):
        l = lcm(l, gcd(m + i * S, D))
    ratioD = D // l
    lS = 1
    for j in (-1, 0, 1):
        lS = lcm(lS, gcd(m + j * D, abs(S)))
    L = ilog(145 * b)
    KD = 0.5 * log(ratioD)
    KS = 0.5 * (ilog(abs(S)) - ilog(lS))
    posdist = all(c > 0 for c in cells) and len(set(cells)) == 9
    expect = 288 if q % 17 in (3, 14) else 4896
    assert ratioD == expect, (q, ratioD)
    assert rows_sq == [False, True, True] and nsq == 6, (q, rows_sq, nsq)
    assert gcd(gcd(m, D), S) == 1                    # primitive
    bs = str(b) if len(str(b)) < 25 else f"{len(str(b))} digits"
    print(f"q={q:2d} b={bs:>20} D/lcm={ratioD:5d} L={L:8.2f} K_D/L={KD/L:.5f} "
          f"K_S/L={KS/L:.3f} squares={nsq} rows(-1,0,1)={rows_sq} pos+distinct={posdist}")
print("all q=2..25: primitive, six squares (rows 0,+1), D/lcm = 4896 except q = 3,14,20 (288); asserts passed")
