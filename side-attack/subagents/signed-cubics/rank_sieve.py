"""Local sufficient condition for all four specialized ranks to be >= 6.

A certificate gives residues of normalized u,v and of all chosen roots (i,j
lexicographic order, center +1), with a row in F_3 for each successful prime.
Run with no arguments to deterministically construct the example TSV.
"""
import csv
from itertools import product
from math import isqrt,prod
from pathlib import Path
from random import Random

cells=list(product(range(-1,2),repeat=2))
def add(P,Q,p,A):
    if P is None: return Q
    if Q is None: return P
    x,y=P; z,w=Q
    if x==z and (y+w)%p==0: return None
    # Equation Y^2=X^3-(1+t)X^2-X+(1+t), A=-(1+t).
    num,den=(3*x*x+2*A*x-1,2*y) if P==Q else (w-y,z-x)
    s=num*pow(den,-1,p)%p; h=(s*s-A-x-z)%p
    return h,(s*(x-h)-y)%p

def mul(n,P,p,A):
    Q=None
    while n:
        if n%2: Q=add(P,Q,p,A)
        P=add(P,P,p,A); n//=2
    return Q

def independent(rows):
    pivots={}
    for row in rows:
        r=list(row)
        for i in range(len(r)):
            if not r[i]: continue
            if i not in pivots:
                pivots[i]=[x*pow(r[i],-1,3)%3 for x in r]; break
            r=[(x-r[i]*y)%3 for x,y in zip(r,pivots[i])]
        else: return False
    return True

def row(p,axis,u,v,root,squares):
    # i,j here form the unit vector for the parameter defining this sibling.
    i,j=((1,0),(-1,0),(0,1),(0,-1))[axis]; h,k=(0,1) if i else (1,0)
    t=(i*u+j*v)%p; A=-1-t
    if t in (0,p-2): return
    n=1+sum(1 if (z:=(x*x-1)*(x-1-t)%p)==0 else 2 if z in squares else 0 for x in range(p))
    if n%3: return
    triples=[]
    for d,e in [(0,0),(i,j),(h,k),(-h,-k),(i+h,j+k),(i-h,j-k)]:
        x=(d*u+e*v)%p
        y=prod(root[c] for c in [(-d,-e),(d,e),(i-d,j-e)])%p
        assert (y*y-(x*x-1)*(x-1-t))%p==0
        triples.append(mul(n//3,(x,y),p,A))
    T=next((P for P in triples if P is not None),None)
    if T is None: return
    assert all(P is None or P[0]==T[0] for P in triples)
    return tuple(0 if P is None else 1 if P==T else 2 for P in triples)

def generate():
    rng=Random(6203); rows=[[] for _ in range(4)]; out=[]
    for p in range(29,2000,6): # primes 5 modulo 6: cyclic rational 3-primary torsion
        if any(p%d==0 for d in range(2,isqrt(p)+1)): continue
        sq={r*r%p:r for r in range((p+1)//2)}
        for _ in range(4000):
            u,v=rng.sample(range(1,p),2); vals=[(1+i*u+j*v)%p for i,j in cells]
            if len(set(vals))<9 or not all(z in sq and z for z in vals): continue
            root={c:(rng.choice((-1,1))*sq[z])%p for c,z in zip(cells,vals)}; root[0,0]=1
            new=[]
            for h in range(4):
                if len(rows[h])==6: continue
                data=row(p,h,u,v,root,sq)
                if data and independent(rows[h]+[data]): new.append((h,data))
            if new:
                for h,data in new:
                    rows[h].append(data);out.append((p,u,v,tuple(root[c] for c in cells),h,data))
                break
        if all(len(r)==6 for r in rows): return out
    raise ArithmeticError('Increase prime search range')

if __name__=='__main__':
    out=generate()
    with Path(__file__).with_name('rank_sieve.tsv').open('w',newline='') as f:
        w=csv.writer(f,delimiter='\t');w.writerow(('p','u','v','nine roots','sibling 0..3','row mod 3'));w.writerows(out)
    print(len(out),'rows at',len(set(r[0] for r in out)),'primes; largest',out[-1][0])
