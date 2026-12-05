"""Exact local square-class tests for rational divisor differences, including at 2."""
import re
from math import comb
from pathlib import Path

QUARTIC = [(5,0,1,3),(4,0,2,2),(2,1,1,2),(-7,2,0,2),
           (-9,0,3,1),(10,1,2,1),(4,2,1,1),(-6,3,0,1),
           (3,2,2,0),(2,3,1,0)]

def run():
    from cypari2 import Pari
    pari=Pari(48*1024**2,384*1024**2)
    raw=Path("logs/EFECoordinateRankElimination.log").read_text()
    expr=re.search(r"^eliminant (.+)$",raw,re.M).group(1).replace("**","^")
    sc=re.search(r"^s\(t\) coefficients in ascending order \[(.+)\]$",raw,re.M).group(1).split(", ")
    f=pari(expr)
    for p, degrees in ((7,[1,9,9,9]),(53,[7,7,7,7])):
        factors=pari.factormod(f,p)
        assert sorted(int(g.poldegree()) for g in factors[0])==degrees
        assert all(e==1 for e in factors[1])
    q,t=pari.polredbest(f,1)
    assert q.poldegree()==28 and f.subst("t",t)==0
    nf=pari.nfinit(q)
    s=pari(0)
    for c in reversed(sc):
        s=s*t+pari(c)
    coeff=[pari(0) for _ in range(5)]
    for v,l,m,_ in QUARTIC:
        for j in range(l+1):
            coeff[j+m]+=v*comb(l,j)*s**j*t**(l-j)
    e,d,c,b,a=coeff
    assert a!=0 and 8*a**2*d==b*(4*a*c-b**2) and 64*a**3*e==(4*a*c-b**2)**2
    points=[(0,0,1),(0,1,0),(0,1,1),(1,-1,1)]
    assert all(sum(v*x**l*y**m*z**n for v,l,m,n in QUARTIC)==0 for x,y,z in points)
    values=[x-y*s-z*t for x,y,z in points]
    assert all(v!=0 for v in values)
    ratios=[v/values[0] for v in values]
    primes=(2,3,5,599699)
    decs={p:list(pari.idealprimedec(nf,p)) for p in primes}
    scalars={2:(1,-1,2,-2,5,-5,10,-10)}
    for p in primes[1:]:
        g=next(n for n in range(2,p) if pow(n,(p-1)//2,p)==p-1)
        scalars[p]=(1,g,p,p*g)
    local_data={}
    for p in primes[1:]:
        local_data[p]=[]
        for pr in decs[p]:
            uniform=pari(p) if int(pr.pr_get_e())==1 else pari.nfbasistoalg(nf,pr[1])
            assert pari.idealval(nf,uniform,pr)==1
            local_data[p].append((pr,uniform,pari.nfmodprinit(nf,pr),p**int(pr.pr_get_f())))
    def square_odd(v,data):
        pr,uniform,red,q=data
        n=int(pari.idealval(nf,v,pr))
        if n%2:
            return False
        residue=pari.nfmodpr(nf,v*uniform**(-n),red)
        return residue**((q-1)//2)==1
    def trivial(v,p):
        if p==2:
            return any(all(pari.nfislocalpower(nf,pr,c*v,2) for pr in decs[p])
                       for c in scalars[p])
        return any(all(square_odd(c*v,data) for data in local_data[p]) for c in scalars[p])
    assert all(trivial(pari(1),p) for p in primes)
    for mask in range(1,8):
        v=pari(1)
        for j in range(3):
            if mask>>j&1:
                v*=ratios[j+1]
        failed=[p for p in (3,5,599699) if not trivial(v,p)]
        if not failed and not trivial(v,2):
            failed=[2]
        print("product mask",mask,"witness primes",failed,flush=True)
        assert failed
    print("independent bitangent classes, ordered points",points,flush=True)


if __name__=="__main__":
    run()

