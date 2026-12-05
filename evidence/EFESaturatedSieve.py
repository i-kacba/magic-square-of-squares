"""Sieve the A and C signed frames after division by their axial Gaussian factors."""
from itertools import product
from math import isqrt
from sympy import I, Poly, ZZ, expand_complex, symbols

x,y = symbols('x y', real=True)
signs = list(product((1,-1), repeat=3))
primes = [n for n in range(3,192) if all(n%d for d in range(2,isqrt(n)+1))]
blocks = (17,41,73,89,97,113,137,193)

def frame(pattern, a, c):
    A, U = a, a.conjugate()
    C, V = c, c.conjugate()
    if pattern == 'A':
        return [U**8*V**4, U**8*C**4, A**6*U**2*C**2*V**2, A**8*C**4]
    return [U**8*V**4, A**8*C**4, A**2*U**6*C**2*V**2, A**8*V**4]

def evaluate(coeff, t, ell):
    total = 0
    for v in coeff:
        total = (total*t + v) % ell
    return total

def run(p):
    u,v = next((u,v) for u in range(1,isqrt(p)+1,2) for v in range(2,isqrt(p)+1,2) if u*u+v*v==p)
    a, c = u+I*v, x+I*y
    hs = [Poly(term,x,y,domain=ZZ) for term in expand_complex((a*c)**2).as_real_imag()]
    for pattern in ('A','C'):
        z = frame(pattern,a,c)
        # Each column has degree four in the variable c.
        parts = [[Poly(part,x,y,domain=ZZ) for part in expand_complex(w).as_real_imag()] for w in z]
        certificates = []
        for s,t,v in signs:
            f = [parts[0][j]+s*parts[1][j]-t*parts[2][j] for j in range(2)]
            g = [parts[0][j]-s*parts[1][j]-v*parts[3][j] for j in range(2)]
            det = f[0]*g[1]-f[1]*g[0]
            cut = v==s if pattern=='A' else v==-1
            if cut:
                minus = t==-s if pattern=='A' else t==1
                det = det.exquo(hs[1 if minus else 0])
            _, det = det.primitive()
            n=det.total_degree()
            assert all(i+j==n for (i,j),_ in det.terms())
            coeff=[int(det.coeff_monomial(x**i*y**(n-i))) for i in range(n,-1,-1)]
            cert=next((ell for ell in primes if coeff[0]%ell and all(evaluate(coeff,k,ell) for k in range(ell))),0)
            certificates.append(cert)
        print(p,pattern,certificates,flush=True)
for p in blocks:
    run(p)
