"""Sieve the rational determinant of the EFE frame on primitive projective lines."""
from itertools import product
from math import isqrt, comb

def prime(n):
    return n >= 2 and all(n%d for d in range(2,isqrt(n)+1))
def gauss(z,w):
    a,b=z
    x,y=w
    return (a*x-b*y,a*y+b*x)
def conj(z):
    return (z[0],-z[1])
def gp(z,n):
    t=(1,0)
    for _ in range(n):
        t=gauss(t,z)
    return t
def factor(z,k,w):
    return gauss(gp(z,k+w),gp(conj(z),k-w))
def cols(pattern,a,c):
    out=[]
    for p,q,r in zip((-2,-2,-1,-2),((0,0,1,1),(0,0,1,1),(0,1,0,1),(0,1,0,1))[pattern],
                     ((-1,1,0,-1),(-1,1,-1,0),(-1,-1,0,1),(-1,1,0,-1))[pattern]):
        z=gp(gauss(factor(a,2,p),factor(c,1,r)),2)
        out.append(conj(z) if q else z)
    return out
def det(z,sign):
    s,t,v=sign
    a,b,c,d=z
    x=[a[i]+s*b[i]-t*c[i] for i in range(2)]
    y=[a[i]-s*b[i]-v*d[i] for i in range(2)]
    return x[0]*y[1]-x[1]*y[0]
signs=list(product((1,-1), repeat=3))
ells=[l for l in range(3,192) if prime(l)]
for p in (17,41,73,89,97,113,137,193):
    a=next((x,y) for x in range(1,isqrt(p)+1,2) for y in range(2,isqrt(p)+1,2) if x*x+y*y==p)
    print("p",p,"a",a,flush=True)
    for pattern in range(4):
        # Precompute the determinant on finite abscissae and at infinity.
        by_t=[cols(pattern,a,(t,1)) for t in range(max(ells))]
        inf=cols(pattern,a,(1,0))
        masks=[]
        for sign in signs:
            hits=[det(z,sign) for z in by_t]
            inf_d=det(inf,sign)
            masks.append(next((ell for ell in ells if inf_d%ell and all(d%ell for d in hits[:ell])),0))
        print(pattern,masks,flush=True)

