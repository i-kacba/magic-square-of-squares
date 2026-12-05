"""Exact checks for projected A/C torus curves, using the workshop's signed factors."""
import contextlib
import io
import runpy
from itertools import product
from itertools import product

from sympy import I, Poly, discriminant, expand, factor, factor_list, gcd, gcdex, symbols

with contextlib.redirect_stdout(io.StringIO()):
    source = runpy.run_path("EFEFullPrimeFactors.py")
x, y = source["x"], source["y"]
w, u = symbols("w u")
invol = source["invol"]
models = source["models"]

checked = {
    "A": [(1, 1, 1), (1, 1, -1), (1, -1, -1)],
    "C": [(-1, 1, 1), (-1, -1, 1), (-1, -1, -1)],
}


def aligned_skew(name, x, y, s, t, v):
    top = x**4*y**2
    if name == "A":
        S, T = 1+s*y**2-t*x**3*y, 1-s*y**2-v*top
        Srec, Trec = top+s*x**4-t*x*y, top-s*x**4-v
    else:
        S, T = 1+s*top-t*x*y, 1-s*top-v*x**4
        Srec, Trec = top+s-t*x**3*y, top-s-v*y**2
    return expand(Srec*T-S*Trec)

for name, (a, b, c, d) in models.items():
    for s, t, v in product((1,-1), repeat=3):
        S, T = a+s*b-t*c, a-s*b-v*d
        exact = expand(x**4*y**2*(invol(S)*T-S*invol(T)))
        reduced = aligned_skew(name,x,y,s,t,v)
        assert exact == reduced
        assert aligned_skew(name,-x,y,s,t,v) == aligned_skew(name,x,y,s,-t,v)
        if name == "A":
            assert aligned_skew(name,I*x,I*y,s,t,v) == -aligned_skew(name,x,y,-s,t,-v)
        else:
            assert aligned_skew(name,I*x,-I*y,s,t,v) == -aligned_skew(name,x,y,-s,t,v)
    print(name, "all eight exact skew identifications and sign changes verified", flush=True)

for name, signs in checked.items():
    a, b, c, d = models[name]
    for s, t, v in signs:
        S, T = a + s*b - t*c, a - s*b - v*d
        det = expand(x**4*y**2 * (invol(S)*T - S*invol(T)))
        aligned_S, aligned_T = expand(x**2*y*S), expand(x**2*y*T)
        assert det == expand(x**4*y**2 *
                             (invol(aligned_S)*aligned_T - aligned_S*invol(aligned_T)))
        scalar, factors = factor_list(det)
        residuals = [f for f, m in factors if f not in (x*y+1, x*y-1) and m == 1]
        assert len(residuals) == 1
        R = residuals[0]
        torus_terms = Poly(R, x, y).terms()
        assert all(i-j+2 >= 0 and (i-j+2) % 2 == 0 for (i, j), _ in torus_terms)
        P = sum(k*w**((i-j+2)//2)*u**j for (i, j), k in torus_terms)
        assert expand(P.subs({w: x**2, u: x*y}) - x**2*R) == 0
        W, U = Poly(P, w).degree(), Poly(P, u).degree()
        D = Poly(discriminant(P, u), w)
        print(name, (s,t,v), "scalar", scalar, "bidegree", (W,U),
              "discriminant degree", D.degree(), "degree deficit", W*(2*U-2)-D.degree(),
              "gcd derivative degree", gcd(D,D.diff()).degree())
        print("D=", factor(D.as_expr()))
        good = []
        for p in (5,7,11,13,17,19,23,29,31,37,41):
            Dp = Poly(D, w, modulus=p)
            if Dp.degree() == D.degree() and gcd(Dp, Dp.diff()).degree() == 0:
                good.append(p)
        print("primes certifying squarefree D:", good)
        assert good and W*(2*U-2)-D.degree() == 1
        p0, pinf = P.subs(w,0), Poly(P,w).nth(W)
        print('fibers w=0 / infinity:', factor(p0), '/', factor(pinf))
        xdeg,ydeg = Poly(R,x).degree(), Poly(R,y).degree()
        assert expand(x**xdeg*y**ydeg*invol(R)+R) == 0
        if U == 4:
            corner = Poly(expand(y**ydeg*R.subs(y,1/y)),x,y)
            quad = sum(k*x**i*y**j for (i,j),k in corner.terms() if i+j==2)
            assert all(i+j>=2 for (i,j),k in corner.terms())
            assert corner.coeff_monomial(x*y) != 0 and corner.coeff_monomial(x**2) == 0
            print('reciprocal boundary node tangent cone:', factor(quad))
        if name == "A" and (s,t,v) == (1,1,1):
            H = -D.exquo(Poly(w,w))
            assert H.degree() == 14 and H.nth(0) == 4
            H11 = Poly(H,w,modulus=11)
            U11,V11,G11 = gcdex(H11,H11.diff())
            assert G11.as_expr() == 1
            print("H coefficient list asc:", list(reversed(H.all_coeffs())))
            print("Bezout U coeff asc:", list(reversed(U11.all_coeffs())))
            print("Bezout V coeff asc:", list(reversed(V11.all_coeffs())))

