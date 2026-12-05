"""Exact Gaussian offset enumeration, Hurwitz cross-checks, and controls."""
from collections import Counter
from functools import cache
from itertools import combinations, product, permutations
from math import gcd,isqrt,prod
from lifts import shell,hopf


def mul(z,w):
    a,b=z;c,d=w
    return a*c-b*d,a*d+b*c


@cache
def choices(p,k):
    for a in range(1,isqrt(p)+1):
        b=isqrt(p-a*a)
        if a*a+b*b==p: break
    assert a*a+b*b==p
    powers=[(1,0)]
    for _ in range(2*k): powers.append(mul(powers[-1],(a,b)))
    return [mul(z,(w[0],-w[1])) for z,w in zip(powers,reversed(powers))]


def offsets(factors):
    e=prod(p**k for p,k in factors); ds=set()
    for parts in product(*(choices(p,k) for p,k in factors)):
        z=(1,1)
        for w in parts: z=mul(z,w)
        x,y=map(abs,z)
        assert x*x+y*y==2*e*e
        d=abs(x*x-e*e)
        if d: ds.add(d)
    assert 2*len(ds)+1==prod(2*k+1 for _,k in factors)
    return e,ds


def check_family(label,boards):
    n=hours=squares=0; peak=0
    for factors in boards:
        e,ds=offsets(factors); n+=1; peak=max(peak,e)
        for a,b in combinations(sorted(ds),2):
            if a+b not in ds: continue
            hours+=1
            if b-a in ds and len({a,b,a+b,b-a})==4: squares+=1
    print(label,'centres',n,'largest',peak,'offset triples',hours,'grids',squares)


def prime(p): return p>=2 and all(p%d for d in range(2,isqrt(p)+1))


def physical(m,a,b):
    return [[m+a,m-a-b,m+b],[m-a+b,m,m+a-b],[m-b,m+a+b,m-a]]


def magic(board):
    return [*board,*zip(*board),[board[i][i] for i in range(3)],[board[i][2-i] for i in range(3)]]


def ap(m,a,b):
    rows=[tuple(m+i*a+j*b for i in (-1,0,1)) for j in (-1,0,1)]
    cols=[tuple(m+i*a+j*b for j in (-1,0,1)) for i in (-1,0,1)]
    return rows+cols+[(m-d,m,m+d) for d in (a+b,a-b)]


def integer_root(k):
    r=isqrt(k)
    return r if r*r==k else None


def controls():
    board=[[529,17,729],[625,425,225],[121,833,321]]
    m,a,b=425,104,304
    assert board==physical(m,a,b)
    roots=[(23,1),(1,17),(27,1),(25,1),(5,17),(15,1),(11,1),(7,17),(1,321)]
    assert len(set(sum(board,[])))==9
    assert [z*z*k for z,k in roots]==sum(board,[])
    assert all(sum(L)==3*m for L in magic(board))
    assert all(x+z==2*y for x,y,z in ap(m,a,b))
    print('K: all 9 exact radical roots, 8 magic lines and 8 progressions')
    e=425;m=e*e; a=373**2-m;b=565**2-m
    board=physical(m,a,b)
    assert len([z for z in sum(board,[]) if integer_root(z)])==7
    assert all(sum(L)==3*m for L in magic(board))
    assert all(x+z==2*y for x,y,z in ap(m,a,b))
    for L in magic(board):
        v=list(map(integer_root,L))
        if not all(v):continue
        g=gcd(*v); reduced=tuple(x//g for x in v)
        for n,goal in dict.fromkeys(((e,tuple(v)),(e//g,reduced))):
            h=Counter(map(hopf,shell(n)))
            counts=h[goal],h[tuple(-x for x in goal)]
            print('Bremner, triple',v,'content',g,'lift norm',n,'signed counts',counts)
            assert bool(sum(counts))==(n!=e or g==1)


def hurwitz_join(factors):
    e,ds=offsets(factors); roots={isqrt(e*e+d) for d in ds|{-d for d in ds}}
    # Four outer lines of a primitive board have primitive, pairwise distinct entries.
    candidates={tuple(sorted(map(abs,v))) for q in shell(e) if gcd(*(v:=hopf(q)))==1
                and len(set(map(abs,v)))==3 and all(abs(x) in roots for x in v)}
    expected={tuple(sorted((isqrt(e*e+d1),isqrt(e*e+d2),isqrt(e*e-d1-d2))))
              for d1,d2 in combinations(ds|{-d for d in ds},2) if -d1-d2 in ds|{-d for d in ds}
              and len({d1,d2,-d1-d2})==3 and gcd(isqrt(e*e+d1),isqrt(e*e+d2),isqrt(e*e-d1-d2))==1}
    assert candidates==expected
    print('direct Hurwitz join',e,'eligible primitive outer triples',len(candidates))


if __name__=='__main__':
    ps=[p for p in range(5,198,4) if prime(p)]
    for r in (2,3): check_family(f'squarefree {r}, primes <=197',
        (tuple((p,1) for p in group) for group in combinations(ps,r)))
    for pat in ((3,1,1),(2,2,1)):
        check_family(f'{pat}, primes <=97',
            (tuple(zip(group,ks)) for group in combinations([p for p in ps if p<=97],3)
             for ks in sorted(set(permutations(pat)))))
    for f in [[(5,1),(13,1)],[(5,1),(13,1),(17,1)]]: hurwitz_join(f)
    controls()
