"""Certify specialization rank >=2 by two independent mod-3/5 reduction constraints."""
from functools import lru_cache
from pathlib import Path
from math import gcd,isqrt
from collections import Counter
from k3_orbits import plus, mean, edges

def mult(n,P,a,p):
    R=None
    while n:
        if n&1: R=plus(R,P,a,p)
        P=plus(P,P,a,p); n//=2
    return R

@lru_cache(None)
def cardinal(v,p):
    return 1+sum(legendre[p][(t*(t+1)*(t+v))%p]+1 for t in range(p))

primes=[n for n in range(5,1000,2) if all(n%d for d in range(2,isqrt(n)+1))]
legendre={p:[0 if i==0 else 1 if pow(i,(p-1)//2,p)==1 else -1 for i in range(p)] for p in primes}

def certificate(x,y,z,ell):
    r=mean(x,y); s=mean(x,z); t=mean(y,z)
    possibilities=set(range(ell+1))  # relation [1:k] or [0:1]
    witness=[]
    for p in primes:
        if x*y*(x*x-y*y)%p==0 or p==ell: continue
        iy=pow(y,-1,p); v=(x*iy)**2%p
        n=cardinal(v,p)
        if n%ell: continue
        a=(v+1,v)
        P=mult(n//ell,(1,2*r*iy%p),a,p)
        D=mult(n//ell,((z*iy)**2%p,2*z*s*t*iy**3%p),a,p)
        if P is None and D is None: continue
        ok={ell} if D is None else set()
        for k in range(ell):
            if plus(P,mult(k,D,a,p),a,p) is None: ok.add(k)
        if possibilities-ok: witness.append((p,sorted(ok)))
        possibilities &= ok
        if not possibilities: return ell,witness
    return None

def main():
    data=sorted((tuple(map(int,l.split())) for l in Path(__file__).with_name('triangles.txt').read_text().splitlines() if l[0].isdigit()),key=lambda t:(t[-1],t))
    counts=Counter(); methods=Counter(); failed=[]
    for vertices in data:
        certs=[]
        for x,y,z in edges(vertices):
            c=certificate(x,y,z,3) or certificate(x,y,z,5) or certificate(x,y,z,7)
            certs.append(c)
            methods[c[0] if c else None]+=1
            if not c:
                a=(x*x+y*y,x*x*y*y)
                P=(y*y,2*y*y*mean(x,y))
                A=plus(plus(P,P,a),P,a)
                assert A[0]==z*z or A[0]*z*z==a[1]
                failed.append((x,y,z))
        counts[sum(c is not None for c in certs)]+=1
        if vertices in data[:5]: print(vertices,certs)
    print('number of certified rank-jumping edge fibres per triangle',counts)
    print('witness primes ell',methods)
    print('failures',len(failed),failed[:20])
if __name__=='__main__': main()
