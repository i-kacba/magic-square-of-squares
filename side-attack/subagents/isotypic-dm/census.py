"""Frobenius obstructions and exact affine identifications for square-grid covers."""
from itertools import combinations, product
from math import isqrt, prod
from collections import defaultdict
from functools import lru_cache
import numpy as np

def factors(family):
    if family == 'u':
        return [(s,k,1) for s in (1,-1) for k in (-1,0,1)]
    return [(1,i,j) for i in (-1,0,1) for j in (-1,0,1)]

def subsets(family):
    n=len(factors(family))
    return [s for k in (range(3,7) if family=='u' else (4,6,8)) for s in combinations(range(n),k)]

def tag(s):
    return ''.join(map(str,s))

def char(p,x):
    return (0,1,-1)[0 if x%p==0 else (1 if pow(int(x%p),(p-1)//2,p)==1 else 2)]

@lru_cache(None)
def places(p,d):
    if d==1: return np.arange(p,dtype='int64').reshape(p,1)
    x=np.arange(p,dtype='int64')
    polys=np.array(list(product(range(p),repeat=d)),dtype='int64')
    polys=polys[polys[:,-1]!=0]
    ev=sum(polys[:,i,None]*x[None,:]**(d-1-i) for i in range(d))+x**d
    return polys[(ev%p!=0).all(axis=1)]

def power_sums(p,z,family):
    ls=factors(family); ss=subsets(family); result={s:[] for s in ss}
    maxg=3 if family=='t' else 2
    leg=np.array([char(p,i) for i in range(p)],dtype='int64')
    block={}
    for d in range(1,maxg+1):
        polys=places(p,d); vals=[]
        for a,b,c in ls:
            root=(-(b*z+c)*a)%p
            norm=(root**d+sum(polys[:,i]*root**(d-1-i) for i in range(d)))*(-a)**d
            vals.append(leg[norm%p])
        for s in ss:
            g=(len(s)-1)//2
            if g<d: continue
            signs=prod((vals[i] for i in s))
            block[s,d]=(int(signs.sum()),int((signs!=0).sum()))
    for s in ss:
        g=(len(s)-1)//2
        inf=0 if len(s)%2 else char(p,prod(ls[i][0] for i in s))
        result[s]=tuple(-sum(d*block[s,d][int((k//d)%2==0)] for d in range(1,k+1) if k%d==0)-inf**k for k in range(1,g+1))
    return result

def frob(p,sp):
    g=len(sp); a=[1]
    for i in range(1,g+1):
        z=-sum(a[i-j]*sp[j-1] for j in range(1,i+1)); assert z%i==0; a.append(z//i)
    return tuple(a+[p**i*a[g-i] for i in range(1,g+1)])

def ell_divs(p,F):
    out=[]
    for a in range(-isqrt(4*p),isqrt(4*p)+1):
        A,B=0,0
        for b in F: A,B=(a*A+B), b-p*A
        if A==B==0: out.append(a)
    return out

def good(p,fam,z):
    ls=factors(fam)
    if len({(-(b*z+c)*a)%p for a,b,c in ls})!=len(ls): return False
    return fam!='u' or all(char(p,1+e*z)==1 for e in (-1,1))

def primes():
    return [p for p in range(11,84) if all(p%d for d in range(2,isqrt(p)+1))]

def gather(fam):
    out=[]
    for p in primes():
        if fam=='t' and p>37: break
        zs=[z for z in range(p) if good(p,fam,z)]
        for z in zs[:4]:
            ps=power_sums(p,z,fam)
            out.append((p,z,{s:frob(p,v) for s,v in ps.items()}))
    return out

def main(fam):
    ss=subsets(fam); data=gather(fam); print(f'family {fam}: {len(data)} reductions')
    groups=defaultdict(list)
    for s in ss: groups[tuple(v[s] for _,_,v in data)].append(s)
    eps=[s for s in ss if (len(s)-1)//2==1]
    prim=[c for c in groups.values() if c[0] in eps]
    for group in groups.values():
        s=group[0]; g=(len(s)-1)//2
        ds=[]
        for p,z,v in data: ds.append(ell_divs(p,v[s]))
        hits=[tag(group_e[0]) for group_e in prim if all(-v[group_e[0]][1] in d for (_,_,v),d in zip(data,ds))]
        print(f'g={g} n={len(group)}',','.join(map(tag,group)), f'no_elliptic={any(not d for d in ds)}', 'matches='+','.join(hits))
    return groups,data

if __name__=='__main__':
    import sys
    main(sys.argv[1])
