# Canonical heights (normalisation hhat ~ (1/2) h(x)) on E_n: y^2 = x^3 - n^2 x by repeated doubling.
from fractions import Fraction as F
from math import log, gcd
def dbl_x(x, n):            # x(2P) on y^2 = x^3 - n^2 x
    return (x*x + n*n)**2 / (4*x*(x*x - n*n))
def hx(x): return log(max(abs(x.numerator), abs(x.denominator)))
def hhat(x, n, it=9):
    for k in range(it): x = dbl_x(x, n)
    return 0.5*hx(x)/4**it
def sf(n):
    s, p = 1, 2
    while p*p <= n:
        c = 0
        while n % p == 0: n //= p; c += 1
        if c % 2: s *= p
        p += 1
    return s*n
def report(n, pts):
    lb = log(2*n*n)/16
    print(f"E_{n}: BST lower bound (1/16)log(2n^2) = {lb:.4f}")
    for name, x in pts:
        h = hhat(F(x), n)
        X = F(x)/n
        print(f"   {name:<34} hhat={h:.4f}  ratio to bound={h/lb:.3f}   (1/2)log num(x/n)={0.5*log(X.numerator):.4f}")
# n = 210: two triangles (5,2) -> hyp 29, (6,1) -> hyp 37; squares in AP with difference 840 = 210*2^2
report(210, [("R  : x = n p/q = 210*5/2", F(525)), ("R' : x = 210*6/1", F(1260)),
             ("P=2R : x = 29^2/4", F(841, 4)), ("P'=2R': x = 37^2/4", F(1369, 4))])
# generic large triangles: n = sf(pq(p^2-q^2)), offset d = 4pq(p^2-q^2), middle root p^2+q^2
for (p, q) in [(1009, 310), (20011, 7778), (300007, 123454), (4000037, 1234566)]:
    assert gcd(p, q) == 1 and (p - q) % 2 == 1
    d = 4*p*q*(p*p - q*q); n = sf(p*q*(p*p - q*q)); k2 = d//n
    hyp = p*p + q*q
    lb = log(2*n*n)/16
    R = hhat(F(n*p, q), n, it=7); P = hhat(F(hyp*hyp, 1)/k2, n, it=7)
    print(f"(p,q)=({p},{q}) n~10^{log(n)/log(10):.1f}: hhat(R)={R:.4f} = {R/lb:.3f} x bound;  hhat(P)={P:.4f} vs log(hyp)={log(hyp):.4f};  hhat(P)/hhat(R)={P/R:.3f}")
