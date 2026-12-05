# Bremner's 7-square grid: two row points on E_b (b = 138600): x = m = 425^2 and x = m+a = 373^2.
from fractions import Fraction as F
from math import log, gcd
b = 138600; m = 425**2; xa = 373**2; a = m - xa
P1 = (F(m), F(205*425*565)); P2 = (F(xa), F(23*373*527))
on = lambda P: P[1]**2 == P[0]**3 - b*b*P[0]
assert on(P1) and on(P2)
def add(P, Q):
    lam = (Q[1]-P[1])/(Q[0]-P[0]); x = lam*lam - P[0] - Q[0]; return (x, lam*(P[0]-x) - P[1])
neg = lambda P: (P[0], -P[1])
def hhat(x, it=7):
    for _ in range(it): x = (x*x + b*b)**2 / (4*x*(x*x - b*b))
    return 0.5*log(max(abs(x.numerator), abs(x.denominator)))/4**it
S = add(P1, P2); D = add(P1, neg(P2))
from math import isqrt
ap, am = isqrt(D[0].denominator), isqrt(S[0].denominator)
print("a =", a, " sqrt(den x(P1-P2)) =", ap, " sqrt(den x(P1+P2)) =", am, " product =", ap*am, " a/product =", F(a, ap*am))
h1, h2, hs, hd = hhat(P1[0]), hhat(P2[0]), hhat(S[0]), hhat(D[0])
print(f"hhat: P1={h1:.4f} (log 425={log(425):.4f})  P2={h2:.4f} (log 373={log(373):.4f})  P1+P2={hs:.4f}  P1-P2={hd:.4f}  parallelogram defect={hs+hd-2*h1-2*h2:.2e}")
pair = (hs - hd)/4
print(f"<P1,P2>={pair:.4f}  cos angle={pair/(h1*h2)**0.5:.4f}  Gram det={(h1*h2-pair*pair):.4f}  => independent: {h1*h2-pair*pair > 1e-6}")
