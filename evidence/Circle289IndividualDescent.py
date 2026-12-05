"""Full rational 2-descent on the four twists for the individual 240/289 fiber.

The cubic has roots 0,64*d,289*d. The homogeneous linear forms are m-r*n
and n for x=m/n in lowest terms with n>0. The fourth class is 1.
No PARI, curve database, analytic rank, or height cutoff is used.
"""
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod
from functools import reduce
from operator import and_

def prime_divisors(n):
    n = abs(n)
    out = set()
    k = 2
    while k*k <= n:
        if n%k == 0:
            out.add(k)
            while n%k == 0:
                n //= k
        k += 1
    if n > 1:
        out.add(n)
    return out

def support(roots):
    return sorted(set().union(*(prime_divisors(a-b) for a,b in combinations(roots,2))))

def charts(M,p):
    return [(r,1) for r in range(M)]+[(1,r) for r in range(0,M,p)]

def masks(forms,p):
    result = set()
    for m,n in charts(p*p,p):
        opts = []
        for a,b in forms:
            v = (a*m+b*n) % (p*p)
            opts.append((0,1) if v == 0 else (int(v%p==0),))
        for row in product(*opts):
            if row[-1] == 0 and sum(row)%2 == 0:
                result.add(row)
    return sorted(result)

def local_filter(forms, p, e):
    """Bit i is set iff the local class can occur at normalized pair number i."""
    M = p**e
    units = [a for a in range(1,M) if a%p]
    sq = {j*j%M for j in range(M)}
    usq = {j*j%M for j in units}
    left = set(units)
    unit_reps = []
    while left:
        u = min(left)
        unit_reps.append(u)
        left -= {u*s%M for s in usq}
    pairs = [(m*u,n*u) for m,n in charts(M,p) for u in unit_reps]
    classes = [u*p**v for v in (0,1) for u in unit_reps]
    table = []
    for a,b in forms:
        vals = [(a*m+b*n)%M for m,n in pairs]
        entry = {}
        for d in classes:
            residues = {d*s%M for s in sq}
            bits = sum(1<<j for j,z in enumerate(vals) if z in residues)
            for s in usq:
                entry[d*s%M] = bits
        table.append(entry)
    return M, table

def enumerate_classes(roots):
    forms = [(1,-r) for r in roots] + [(0,1)]
    bad = support(roots)
    patterns = [masks(forms,p) for p in bad]
    a,b,c = sorted(roots)
    samples = [Fraction(a+b,2),c+1]
    signs = [tuple(1 if t>r else -1 for r in roots)+(1,) for t in samples]
    print("support",bad,"masks",list(map(len,patterns)),"sign patterns",len(signs))
    filters = [local_filter(forms,p,6 if p==2 else 2) for p in bad]
    survivors = set()
    for row in product(*patterns):
        absolute = [prod(p for j,p in enumerate(bad) if row[j][i]) for i in range(len(forms))]
        for sign in signs:
            d = tuple(a*s for a,s in zip(absolute,sign))
            if all(reduce(and_,(col[k%M] for col,k in zip(table,d))) for M,table in filters):
                survivors.add(d)
    return sorted(survivors)

def squarefree(x):
    sign = 1 if x > 0 else -1
    x = abs(x)
    for p in prime_divisors(x):
        while x%(p*p)==0:
            x //= p*p
    return sign*x

def torsion_classes(roots):
    rows = {(1,1,1,1)}
    for t in roots:
        ds = [squarefree(t-e) if t!=e else 1 for e in roots]
        ds[roots.index(t)] = squarefree(prod(ds))
        rows.add(tuple(ds+[1]))
    return rows

def torsion_bound(roots):
    size=0
    evidence=[]
    for p in (11,13,29):
        if any((a-b)%p==0 for a in roots for b in roots if a!=b):
            continue
        residues=[0]*p
        for y in range(p):
            residues[y*y%p]+=1
        count=1+sum(residues[prod(x-e for e in roots)%p] for x in range(p))
        size=gcd(size,count)
        evidence.append((p,count))
    return size,evidence

def main():
    for d in (-1,119,161,-391):
        roots=[0,64*d,289*d]
        image=set(enumerate_classes(roots))
        tors=torsion_classes(roots)
        if d==-1:
            for x,y in [(-136,1224),(136,3400)]:
                assert prod(x-r for r in roots)==y*y
                slope=Fraction(sum(prod(x-r for j,r in enumerate(roots) if j!=i) for i in range(3)),2*y)
                doubled=slope*slope+sum(roots)-2*x
                assert doubled==0
                tors.add(tuple(squarefree(x-r) for r in roots)+(1,))
        assert len(tors)==4 and image==tors
        size,evidence=torsion_bound(roots)
        assert size==(8 if d==-1 else 4)
        print("d =",d,"Kummer image =",sorted(tors),"rank = 0, torsion order =",size)
        print("good reductions (prime, order) =",evidence)
    print("All four complete 2-descent and torsion certificates passed.")

if __name__=="__main__":
    main()
