# Rational (B)-shaped pairs ([M]U_1, [M]U_2), M even, in rank-two lattices of rational doubles:
# the referee's counter-family (depth/PART2.md 1.1) at members k = 3,5,7,9, multiplied by M = 2, 4.
# Proposition 1.4 there excludes these from being board pairs only for ODD multiples; even multiples are open.
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import *
from heights import hhat_X
from sage.all import EllipticCurve, QQ, ZZ
C = EllipticCurve(QQ, [0, 30, 0, 144, 0])   # Y^2 = X(X+24)(X+6) = X^3 + 30X^2 + 144X
G = C(3, 27)
def strip(N, f):
    N = abs(N)
    while True:
        g = gcd(N, abs(f))
        if g == 1: return N
        N //= g
def B_of(x):
    d = int(QQ(x).denominator()); b = isqrt(d); assert b*b == d; return b
for k in (3, 5, 7, 9):
    X = (k*G)[0]; t = (X/3).sqrt(); a, b = t.numerator(), t.denominator()
    F = (t*t+8)*(t*t+2)*(t*t-4)
    Fp = ZZ(F.numerator()*F.denominator()).squarefree_part()
    w = (F/Fp).sqrt(); n = ZZ(6*Fp).squarefree_part(); kk = (QQ(6*Fp)/n).sqrt()
    E = EllipticCurve(QQ, [-n*n, 0])
    R = [E(Fp*x/kk**2, Fp**2*w*z/kk**3) for (x, z) in ((t*t+2, 1), (-2-16/t**2, 8/t**3))]
    line = []
    for M in (2, 4, 8):   # U_i = 2R_i; pairs [M/2]U_i ... report M = multiplier on the doubles U_i
        pass
    U = [2*P for P in R]
    for M in (1, 2, 4):
        V = [M*P for P in U]
        g = strip(gcd(B_of(V[0][0]), B_of(V[1][0])), 2*n)
        hs = sum(hhat_X(Fr(int(QQ(P[0]/n).numerator()), int(QQ(P[0]/n).denominator()))) for P in V)
        line.append(f"M={M}: log g_n/log n={lg(g)/lg(abs(n)):.3f} (log g_n={lg(g):.2f}, h+h={hs:.1f})")
    print(f"k={k}: t={a}/{b if b<10**25 else '...'}, log n={lg(abs(n)):.2f} | " + " | ".join(line), flush=True)
