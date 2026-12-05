"""Exhaustive signed Hurwitz fibres and independent integer sphere enumeration."""
from collections import Counter, defaultdict
from itertools import permutations, product
from math import gcd, isqrt
from fractions import Fraction


def mul(q, t):
    a,b,c,d=q; w,x,y,z=t
    return (a*w-b*x-c*y-d*z,a*x+b*w+c*z-d*y,
            a*y-b*z+c*w+d*x,a*z+b*y-c*x+d*w)


def shell(n):
    lim=isqrt(4*n)
    for par in (0,1):
        start=-lim+(lim+par)%2
        pairs=defaultdict(list)
        for a,b in product(range(start,lim+1,2),repeat=2):
            v=a*a+b*b
            if v<=4*n: pairs[v].append((a,b))
        for v, left in list(pairs.items()):
            for x,y in product(left,pairs.get(4*n-v,())): yield x+y


def hopf(q):
    a,b,c,d=q
    v=mul(mul(q,(0,1,1,1)),(a,-b,-c,-d))
    assert v[0]==0 and all(k%4==0 for k in v)
    return tuple(k//4 for k in v[1:])


def positive_sphere(n):
    for a in range(n+1):
        left=3*n*n-a*a
        for b in range(a,isqrt(left//2)+1):
            c=isqrt(left-b*b)
            if c*c==left-b*b: yield a,b,c


def eisenstein_reps(k):
    return sum(x*x-x*y+y*y==k for x in range(-2*isqrt(k)-1,2*isqrt(k)+2)
               for y in range(-2*isqrt(k)-1,2*isqrt(k)+2))


def verify(n):
    actual=Counter(map(hopf,shell(n)))
    expected=Counter()
    canonical=[]
    for pos in positive_sphere(n):
        g=gcd(*pos); m=n//g
        assert n%g==0 and m%2
        counts=(eisenstein_reps(g),eisenstein_reps(g//2) if g%2==0 else 0)
        for w in set(permutations(pos)):
            if g==1:
                canonical.append(tuple(k if k%4==n%4 else -k for k in w))
            for signs in product((1,-1),repeat=3):
                v=tuple(t*s for t,s in zip(w,signs)); x,y,z=(t//g for t in v)
                idx=int((x*y*z*m)%4!=1)
                if counts[idx]: expected[v]=counts[idx]
    assert actual==expected,(n,actual-expected,expected-actual)
    return canonical,sum(actual.values()),len(actual)


def prod3(w): return w[0]*w[1]*w[2]


def square(f):
    return isqrt(f.numerator)**2==f.numerator and isqrt(f.denominator)**2==f.denominator


def counterexample(vectors):
    buckets=defaultdict(list)
    for x,y,z in vectors:
        for u,w in buckets[x]:
            if sorted(map(abs,(y,z)))==sorted(map(abs,(u,w))): continue
            half=2*(1+Fraction(y*u+z*w,y*y+z*z))
            if half and not square(half): return (x,y,z),(x,u,w),half
        buckets[x].append((y,z))


if __name__=='__main__':
    ex=None
    for n in list(range(1,81))+[425,1105]:
        v,qs,images=verify(n)
        if ex is None and (bad:=counterexample(v)): ex=n,bad
        if n in (5,25,65,80,425,1105): print('radius, shell size, image size, signed primitive points',n,qs,images,8*len(v))
    print('first signed left-only counterexample:',ex)
    pos=[w for p in positive_sphere(61) if gcd(*p)==1 and len(set(p))==3
         for w in set(permutations(p)) if prod3(w)*61%4==1]
    print('positive distinct-root left-only counterexample at 61:',counterexample(pos))
    assert mul((1,2,0,0),(2,0,3,0))==mul((2,1,2,2),(2,0,0,1))
