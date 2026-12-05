"""Finite exact tests of the spinor character and its six-line consequence."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd, isqrt, prod
from functools import reduce
from operator import xor

def c3(x):
    assert x % 3
    return 1 if x % 3 == 1 else -1

def c4(x):
    assert x % 2
    return 1 if x % 4 == 1 else -1

def c12(x):
    return c3(x) * c4(x)

def sphere(limit):
    counts = Counter()
    for w in range(1, limit + 1, 2):
        if w % 3 == 0:
            continue
        for x in range(1, w + 1, 2):
            for y in range(x, isqrt((3*w*w - x*x)//2) + 1, 2):
                z2 = 3*w*w-x*x-y*y
                z = isqrt(z2)
                if z*z != z2:
                    continue
                g = gcd(x, y, z)
                assert c12(x*y*z) == c4(w) * c3(g), (w,x,y,z,g)
                counts['all'] += 1
                counts['primitive'] += (g == 1)
    print('positive sorted sphere triples, odd radii coprime to 3 through', limit, dict(counts))

def local_square(x,p):
    k=0
    while x%p==0:
        x//=p; k+=1
    return k%2==0 and (x%8==1 if p==2 else pow(x,(p-1)//2,p)==1)

def inferred_checks(e,h,k):
    # B,H form the pair at offset h = a+b, D,F at k = a-b.
    B,H,D,F=[isqrt(e*e+t) for t in (-h,h,-k,k)]
    def middle(x,z): return c12(x*z*gcd(x,z))
    A,C,G,I=middle(F,H),middle(D,H),middle(B,F),middle(B,D)
    a,b=(h+k)//2,(h-k)//2
    def diag(off,lo,hi):
        g2=gcd(e*e,off); g=isqrt(g2)
        return g*g==g2 and lo*hi*c12(e)==c3(g)
    return (A*C*c12(B)==1, G*I*c12(H)==1, A*G*c12(D)==1, C*I*c12(F)==1,
            diag(a,A,I),diag(b,C,G))

def edge_census(limit):
    # A primitive center has only split prime divisors. Mark precisely these integers.
    ok = bytearray([1])*(limit+1)
    prime = bytearray([1])*(limit+1)
    for p in range(2,limit+1):
        if not prime[p]:
            continue
        prime[p*p::p] = bytes(len(prime[p*p::p]))
        if p%4 != 1:
            ok[p::p] = bytes(len(ok[p::p]))
    pairs = defaultdict(list)
    for u in range(2, isqrt(limit)+1):
        for v in range(1, min(u-1, isqrt(limit-u*u))+1):
            if (u-v)%2 == 0 or gcd(u,v) != 1:
                continue
            n = u*u+v*v
            d = 4*u*v*(u*u-v*v)
            for g in range(1, limit//n+1):
                if ok[n*g]:
                    pairs[n*g].append((d*g*g, g))
    counts = Counter()
    partial = Counter()
    samples = {}
    locally_eligible=Counter()
    sieve_example=None
    passes=Counter()
    for e, directions in sorted(pairs.items()):
        assert len({d for d,g in directions}) == len(directions)
        fence=e; exponents={}
        for p in range(5,isqrt(e)+1,4):
            while fence%p==0:
                exponents[p]=exponents.get(p,0)+1; fence//=p
        if fence>1: exponents[fence]=1
        depth=sum(exponents.values())
        support_ok=(len(exponents)>=4 or (len(exponents)==3 and depth>=5))
        balance_ok=all((p**k)**4 < 3*e*e for p,k in exponents.items())
        for (h,gh),(k,gk) in combinations(directions,2):
            if gcd(gh,gk)>1:
                continue
            counts['primitive pairs']+=1
            keep = c3(gh*gk)==1
            counts['pass' if keep else 'fail']+=1
            a,b=(h+k)//2,abs(h-k)//2
            ds=(a,b,h,k)
            if len(set(ds))<4 or not b:
                counts['collision']+=1
                continue
            corners=[e*e+a,e*e-a,e*e+b,e*e-b]
            n=sum(isqrt(x)**2==x for x in corners)
            if support_ok and balance_ok and all(local_square(y,p) for y in corners for p in (2,3,*exponents)):
                locally_eligible[keep]+=1
                checks=inferred_checks(e,h,k)
                passes['all outer']+=all(checks[:4])
                passes['all outer and diagonals']+=all(checks)
                assert not all(checks[:4]) or keep
                if not keep and sieve_example is None: sieve_example=(e,h,k,gh,gk,corners)
            partial[keep,n]+=1
            samples.setdefault((keep,n),(e,h,k,gh,gk,corners))
            assert n<4 or keep
    print('edge pair selections, center <=',limit, dict(counts))
    print('after center support/depth, block balance and corner local squares at 2,3 and p|e',sorted(locally_eligible.items()),'first new rejection',sieve_example)
    print('locally eligible passing inferred corner signs',dict(passes))
    print('number of square corners among eligible pairs', sorted(partial.items()))
    for key in [(False,2),(True,2),(True,3),(False,3)]:
        if key in samples: print('example (survives, square corners) etc.',key,samples[key])

LINES='ABC GHI ADG CFI DEF BEH AEI CEG FAH DCH BGF BID'.split()
def relations():
    masks=[sum(1<<(ord(c)-65) for c in line) for line in LINES]
    basis={}
    for n in range(1,13):
        for indices in combinations(range(12),n):
            if reduce(xor,(masks[i] for i in indices),0):continue
            b=sum(1<<i for i in indices)
            while b and b.bit_length() in basis: b^=basis[b.bit_length()]
            if b:
                basis[b.bit_length()]=b
                print('independent line dependency:', ' '.join(LINES[i] for i in indices))
    assert len(basis)==3

def k_control():
    squares=[529,17,729,625,425,225,121,833,321]
    print('K residues modulo 24:', [x%24 for x in squares])
    assert len(set(squares))==9
    for line in LINES[:8]:
        assert sum(squares[ord(c)-65] for c in line)==1275
    for line in LINES[4:]:
        x,w,z=[squares[ord(c)-65] for c in line]; assert x+z==2*w
    signs=defaultdict(list)
    for r,t in product((1,-1), repeat=2):
        X=dict(zip('ABCDEFGHI',[23,r,27,25,5*r,15,11,7*r,t]))
        for L in LINES:
            w=X['E'] if L in LINES[:8] else X[L[1]]
            signs[L].append(c4(w*prod(X[c] for c in L)))
    for L,vals in signs.items(): print(L, ''.join('+' if s==1 else '-' for s in vals))
    assert {L for L in LINES[:8] if len(set(signs[L]))>1} == {'GHI','ADG','CFI','AEI'}
    assert all(len(set(signs[L]))>1 for L in LINES[8:])

if __name__=='__main__':
    k_control(); relations(); sphere(501); edge_census(100000)
