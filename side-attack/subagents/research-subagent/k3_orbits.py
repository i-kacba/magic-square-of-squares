"""Primitive-height descent and reduction tests for the three coordinate fibrations."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt, lcm
from pathlib import Path

def mean(x,y):
    a=(x*x+y*y)//2
    b=isqrt(a)
    assert 2*b*b==x*x+y*y
    return b

def edges(t):
    for i,j in combinations(range(3),2):
        yield t[i],t[j],t[3-i-j]

def prim(v):
    d=lcm(*(q.denominator for q in v))
    ints=[int(t*d) for t in v]
    g=gcd(*ints)
    return tuple(sorted(abs(x)//g for x in ints))

def plus(A,B,a,p=0):
    if A is None or B is None: return B if A is None else A
    x,y=A; u,v=B
    if x==u and ((y+v)%p==0 if p else y==-v): return None
    n,d=(3*x*x+2*a[0]*x+a[1],2*y) if A==B else (v-y,u-x)
    m=n*pow(d,-1,p)%p if p else F(n,d)
    xx=m*m-a[0]-x-u; yy=m*(x-xx)-y
    return (xx%p,yy%p) if p else (xx,yy)

def local_diag_possible(x,y,z,p):
    if x*y*(x*x-y*y)%p==0: return True
    a=(x*x+y*y,x*x*y*y)
    P=(y*y%p,2*y*y*mean(x,y)%p)
    D=z*z%p
    step=plus(P,P,a,p)
    A=P
    while True:
        if A is None and D==0: return True  # T0 + infinity has X=0
        if A is not None and (A[0]==D or A[0]*D%p==a[1]%p): return True
        A=plus(A,step,a,p)
        if A==P: return False

def moves(t):
    results=set()
    for x,y,z in edges(t):
        a=(x*x+y*y,x*x*y*y)
        D=(z*z,2*z*mean(x,z)*mean(y,z))
        P=(y*y,2*y*y*mean(x,y))
        step=plus(P,P,a)
        for B in (None,step,(step[0],-step[1])):
            V=plus(D,B,a)
            if V is None or V[0]==0: continue
            X=F(V[0]); n,d=isqrt(X.numerator),isqrt(X.denominator)
            assert n*n==X.numerator and d*d==X.denominator
            w=F(n,d)
            for q in (w,F(x*y)/w):
                h=prim((x,y,q))
                for b,c in combinations(h,2): mean(b,c)
                results.add(h)
    return results

def jac(a,b):
    assert b>0 and b%2
    s=1
    while a:
        while a%2==0:
            a//=2
            if b%8 in (3,5): s=-s
        a,b=b,a
        if a%4==b%4==3: s=-s
        a%=b
    return s if b==1 else 0

def characters(t):
    entries=[]
    for x,y,z in edges(t):
        g=gcd(x,y); x//=g; y//=g; r=mean(x,y)
        entries.append((jac(x,y),jac(y,x),jac(x,r),jac(y,r),jac(r,x),jac(r,y)))
    from math import prod
    return tuple(prod(vals) for vals in zip(*entries))

def main():
    path=Path(__file__).with_name('triangles.txt')
    data=sorted((tuple(map(int,l.split())) for l in path.read_text().splitlines() if l[0].isdigit()),key=lambda t:(t[-1],t))
    incidence=defaultdict(list)
    for t in data:
        for x,y,_ in edges(t):
            g=gcd(x,y); incidence[x//g,y//g].append(t)
    minima=[]
    for t in data:
        if all(incidence[x//gcd(x,y),y//gcd(x,y)][0][-1]>=t[-1] for x,y,z in edges(t)): minima.append(t)
    moduli=[p for p in range(3,252,2) if all(p%q for q in range(2,isqrt(p)+1))]
    excluded=[]
    for t in minima:
        witness=[next((p for p in moduli if not local_diag_possible(x,y,z,p)),None) for x,y,z in edges(t)]
        if all(witness): excluded.append((t,witness))
    print('primitive, strict height minima (all nondegenerate edge moves), also unable to reach diagonal by generic fibre translations:',len(data),len(minima),len(excluded))
    print('first examples, witnessing primes by fixed edge:',excluded[:6])
    for N in (10000,100000,1000000,10000000,50000000):
        print('bound, triangles, minima, exclusion certified:',N,sum(t[-1]<=N for t in data),sum(t[-1]<=N for t in minima),sum(t[-1]<=N for t,p in excluded))
    changes=Counter(); totals=Counter(); witness={}
    for t in data:
        c=characters(t)
        for v in moves(t):
            if len(set(v))<3 or v==t: continue
            h=characters(v)
            mask=sum((u!=w)<<i for i,(u,w) in enumerate(zip(c,h)))
            changes[mask]+=1
            witness.setdefault(mask,(t,v,c,h))
            totals['moves']+=1
    print('directed nontrivial moves (including outside bound):',totals['moves'])
    print('Jacobi product change masks:',sorted(changes.items()))
    stable=[m for m in range(64) if all((m&d).bit_count()%2==0 for d in changes)]
    print('invariant monomials products of six characters:',stable)
    print('signature multiplicities:',Counter(characters(t) for t in data))
    for d,example in sorted(witness.items()):
        if d: print('first changed example',d,example);break

if __name__=='__main__': main()
