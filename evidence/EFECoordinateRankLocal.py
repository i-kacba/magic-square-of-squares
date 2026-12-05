"""Exact local square-class tests for rational divisor differences, including at 2."""
import re
import subprocess
import sys
from pathlib import Path

def run():
    from cypari2 import Pari
    pari=Pari(48*1024**2,384*1024**2)
    raw=Path("logs/EFECoordinateRankElimination.log").read_text()
    expr=re.search(r"^eliminant (.+)$",raw,re.M).group(1).replace("**","^")
    sc=re.search(r"^s\(t\) coefficients in ascending order \[(.+)\]$",raw,re.M).group(1).split(", ")
    f=pari(expr)
    q,t=pari.polredbest(f,1)
    nf=pari.nfinit(q)
    s=pari(0)
    for c in reversed(sc):
        s=s*t+pari(c)
    points=[(0,0,1),(0,1,0),(0,1,1),(0,5,-9),(1,-1,1),(1,0,0),(1,1,-1),
            (3,-2,0),(3,-1,-3),(7,0,-6),(9,29,-45),(15,5,3),(21,-31,-49)]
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
    combinations=[pari(1)]
    basis=[]
    for point,v in zip(points[1:],ratios[1:]):
        if any(all(trivial(v*w,p) for p in primes) for w in combinations):
            continue
        combinations += [v*w for w in combinations]
        basis.append(point)
        print("local bitangent class basis accumulated",basis,flush=True)
        if len(basis)==3:
            print("three independent local classes; base",points[0],"primes",primes,flush=True)
            return
    print("joint local class rank",len(basis),"base",points[0],"primes",primes,flush=True)

if len(sys.argv)>1:
    run()
else:
    try:
        subprocess.run([sys.executable,__file__,"local"],check=True,timeout=45)
    except subprocess.TimeoutExpired:
        print("45-second local-class stage budget exhausted",flush=True)

