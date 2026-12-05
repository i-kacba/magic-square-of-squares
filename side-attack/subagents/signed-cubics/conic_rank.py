"""Exact point counts for the (1-u^2)-twist over F_p(u), for p=5,7.

L(T)=exp(sum_n sum_{u in P1(F_{p^n})} a(u) T^n/n) has degree four.
Cusp/nodal character sums give the additive/multiplicative local trace too.
"""
from itertools import product

def field(p,n):
    q=p**n
    ds=[tuple((z//p**j)%p for j in range(n)) for z in range(q)]
    def pack(a):return sum((x%p)*p**j for j,x in enumerate(a))
    # Find a monic polynomial for which X generates the multiplicative group.
    if n==1: polys=([(-i)%p] for i in range(1,p))
    else: polys=product(range(p),repeat=n)
    for poly in polys:
        z=1; exp=[]; seen=set()
        while z not in seen and z:
            exp.append(z);seen.add(z); a=ds[z]; z=pack([a[i-1]-a[-1]*poly[i] if i else -a[-1]*poly[0] for i in range(n)])
        if len(exp)==q-1: break
    else: raise ValueError('primitive polynomial')
    log={a:i for i,a in enumerate(exp)}
    def mul(a,b):return exp[(log[a]+log[b])%(q-1)] if a and b else 0
    def add(a,b):return pack([x+y for x,y in zip(ds[a],ds[b])])
    def neg(a):return pack([-x for x in ds[a]])
    # Product of three quadratic characters gives the trace with three lookups.
    ch=[0]+[1 if log[z]%2==0 else -1 for z in range(1,q)]
    shift=[[ch[pack([a-b for a,b in zip(dx,dy)])] for dx in ds] for dy in ds]
    return q,add,mul,neg,ch,shift

def local_sum(p,n):
    q,add,mul,neg,ch,shift=field(p,n);total=0
    for u in range(q):
        d=add(1,neg(mul(u,u))); a=mul(2,d); b=mul(add(2,u),d)
        total-=sum(x*y*z for x,y,z in zip(ch,shift[a],shift[b]))
    return total # additive fibre at infinity

def l_polynomial(p):
    sums=[local_sum(p,n) for n in range(1,5)]
    coeff=[1]
    for n in range(1,5):
        v=sum(sums[i-1]*coeff[n-i] for i in range(1,n+1)); assert v%n==0;coeff.append(v//n)
    reduced=coeff[:]; order=0
    while len(reduced)>1:
        div=[reduced[0]]
        for c in reduced[1:-1]: div.append(c+p*div[-1])
        if reduced[-1]!=-p*div[-1]: break
        reduced=div;order+=1
    return sums,coeff,order,reduced

if __name__=='__main__':
    print(5,l_polynomial(5))
