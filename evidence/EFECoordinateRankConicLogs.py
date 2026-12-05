"""Tiny logarithms of rational divisor classes from split conic sections at 7."""
from collections import Counter
from itertools import combinations, combinations_with_replacement

from EFECoordinateRankCanonical import (
    POINTS, canon, cross, dot, f, local_log, polynomial_shift, valuation,
    vector_rows,
)

EXPONENTS = ((2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1))


def conic_jets(q, p, modulus):
    k = next(i for i in (2,1,0) if q[i]%p)
    a,b = (k+1)%3,(k+2)%3
    if f(q,b)%p==0:
        a,b=b,a
    series = [[q[j]] for j in range(3)]
    series[a] += [1]
    inv=pow(f(q,b),-1,modulus)
    for i in range(1,5):
        coefficient = polynomial_shift(q,series,(a,b),None,i)[i]
        series[b].append(-coefficient*inv%modulus)
    columns=[]
    for exponents in EXPONENTS:
        factors=[series[j] for j,e in enumerate(exponents) for _ in range(e)]
        left,right=(s+[0]*(5-len(s)) for s in factors)
        columns.append([sum(left[j]*right[i-j] for j in range(i+1))%modulus
                        for i in range(5)])
    return list(zip(*columns))


def equation(rows,p,modulus):
    rows=[list(r) for r in rows]
    pivots=[]
    for col in range(6):
        i=len(pivots)
        at=next((j for j in range(i,5) if rows[j][col]%p),None)
        if at is None:
            continue
        rows[i],rows[at]=rows[at],rows[i]
        inv=pow(rows[i][col],-1,modulus)
        rows[i]=[u*inv%modulus for u in rows[i]]
        for j in range(5):
            if j!=i:
                m=rows[j][col]
                rows[j]=[(u-m*v)%modulus for u,v in zip(rows[j],rows[i])]
        pivots.append(col)
    if len(pivots)<5:
        return None
    free=next(j for j in range(6) if j not in pivots)
    coeff=[0]*6
    coeff[free]=1
    for i,j in enumerate(pivots):
        coeff[j]=-rows[i][free]%modulus
    return coeff


def monomials(q,diff=None):
    out=[]
    for exponents in EXPONENTS:
        exponents=list(exponents)
        v=1
        if diff is not None:
            v=exponents[diff]
            if not v:
                out.append(0)
                continue
            exponents[diff]-=1
        for x,e in zip(q,exponents):
            v*=x**e
        out.append(v)
    return out


def lift(q, coeff, p, precision):
    k=next(i for i in (2,1,0) if q[i]%p)
    a,b=(k+1)%3,(k+2)%3
    q=list(q)
    v=p
    for _ in range(precision-1):
        c,d=f(q,a)%p,f(q,b)%p
        ca,cb=(dot(coeff,monomials(q,j))%p for j in (a,b))
        e,g=f(q)//v,dot(coeff,monomials(q))//v
        inv=pow(c*cb-d*ca,-1,p)
        q[a]+=v*((d*g-e*cb)*inv%p)
        q[b]+=v*((e*ca-c*g)*inv%p)
        v*=p
    assert f(q)%v==dot(coeff,monomials(q))%v==0
    return q


def main():
    p,precision=7,6
    modulus=p**(precision+1)
    discs={}
    for point in POINTS:
        q=canon(point,p)
        discs.setdefault(q,point)
    coords={}
    for q,P in discs.items():
        k=next(i for i in (2,1,0) if q[i]%p)
        coords[q]=[v*pow(P[k],-1,modulus)%modulus for v in P]
    jets={q:conic_jets(a,p,modulus) for q,a in coords.items()}
    old_rows=vector_rows(p,precision)
    base=next((a,b,cross(a[1],b[1])) for a,b in combinations(old_rows,2)
              if any(x%p**3 for x in cross(a[1],b[1])))
    count=0
    for seeds in combinations_with_replacement(discs,5):
        counts=Counter(seeds)
        rows=[row for q,m in counts.items() for row in jets[q][:m]]
        coeff=equation(rows,p,modulus)
        if coeff is None:
            continue
        extra=[q for q,j in jets.items() if q not in counts and
               dot(j[0],coeff)%p==0 and dot(j[1],coeff)%p]
        if len(extra)!=3:
            continue
        assert all(dot(row,coeff)%modulus==0 for row in rows)
        count+=1
        integrals=[local_log(lift(q,coeff,p,precision+1),coords[q],p,precision,modulus)
                   for q in extra]
        row=tuple(sum(v)%p**precision for v in zip(*integrals))
        determinant=dot(base[2],row)%p**precision
        if determinant:
            print("tiny log base rows",base[:2],flush=True)
            print("conic seed rational points",tuple(discs[q] for q in seeds),flush=True)
            print("conic extra rational points",tuple(discs[q] for q in extra),flush=True)
            print("conic coefficients mod",modulus,coeff,flush=True)
            print("tiny log row",row,"determinant mod",p**precision,determinant,
                  "valuation",valuation(determinant,p),flush=True)
            return
    print("conic sections tested",count,"no independent triple at precision",precision,flush=True)


if __name__=="__main__":
    main()

