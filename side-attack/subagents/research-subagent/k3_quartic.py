"""Quartic character of 2 at prime divisors congruent to 1 mod 8."""
from pathlib import Path
from functools import cache
from math import gcd,isqrt,prod
from k3_orbits import mean, edges
from collections import Counter

@cache
def chi(n):
    value=1; p=3
    while p*p<=n:
        if n%p==0:
            exponent=0
            while n%p==0:
                exponent+=1; n//=p
            if exponent%2 and p%8==1 and pow(2,(p-1)//4,p)!=1: value=-value
        p+=2
    if n%8==1 and n>1 and pow(2,(n-1)//4,n)!=1: value=-value
    return value

data=sorted((tuple(map(int,l.split())) for l in Path(__file__).with_name('triangles.txt').read_text().splitlines() if l[0].isdigit()),key=lambda t:(t[-1],t))
flips=Counter(); first={}
for t in data:
    x,y,z=t; g=gcd(x*y,y*z,z*x)
    # Under inversion (x,y,z)->(yz,xz,xy)/g, the mean for (yz,xz)/g is z*r_xy/g.
    def sigma(v): return prod(map(chi,v))
    vm=sigma(t); mm=sigma(mean(x,y) for x,y,z in edges(t))
    dn=chi(g); vm2=dn; mm2=vm*mm*dn
    mask=(vm!=vm2)+2*(mm!=mm2); flips[mask]+=1
    first.setdefault(mask,(t,tuple(sorted(v//g for v in (x*y,x*z,y*z))),vm,vm2,mm,mm2))
    if max(t)<=10000:
        u=tuple(sorted(v//g for v in (x*y,x*z,y*z)))
        assert sigma(u)==vm2 and sigma(mean(x,y) for x,y,z in edges(u))==mm2
print('change masks on reciprocal moves',sorted(flips.items()))
for key in sorted(first): print(key,first[key])
from k3_orbits import moves
census=set(data); freq=Counter(); ex={}
for t in data:
    for u in moves(t)&census:
        if u<=t: continue
        a=sigma(t); b=sigma(u); c=sigma(mean(x,y) for x,y,z in edges(t)); d=sigma(mean(x,y) for x,y,z in edges(u))
        mask=(a!=b)+2*(c!=d); freq[mask]+=1; ex.setdefault(mask,(t,u,a,b,c,d))
print('change masks on all tested distinct census-neighbour pairs',sorted(freq.items()))
for key in sorted(ex): print(key,ex[key])
