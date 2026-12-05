"""Look for a surviving formal profile at larger squarefree centers."""
from itertools import combinations, product
from math import gcd,isqrt,prod
from census import inferred_checks,local_square

def mul(z,w):
    a,b=z;c,d=w
    return a*c-b*d,a*d+b*c

def directions(ps):
    e=prod(ps); choices=[]
    for p in ps:
        a,b=next((a,isqrt(p-a*a)) for a in range(1,isqrt(p)+1) if isqrt(p-a*a)**2==p-a*a)
        x,y=mul((a,b),(a,b)); choices.append(((x,y),(p,0),(x,-y)))
    out=set()
    for zs in product(*choices):
        q=(1,1)
        for z in zs:q=mul(q,z)
        d=abs(q[0]**2-e*e)
        if d:out.add((d,gcd(e,q[0])))
    assert len(out)==(3**len(ps)-1)//2
    return sorted(out)

def find():
    primes=[17,41,73,89,97,113,137,193,241,281,313,337]
    assert all(p%8==1 and all(p%d for d in range(2,isqrt(p)+1)) for p in primes)
    for ps in combinations(primes,4):
        e=prod(ps)
        for (h,gh),(k,gk) in combinations(directions(ps),2):
            if gcd(gh,gk)>1 or not any(p%3==2 and gh*gk%p==0 for p in ps):continue
            a,b=(h+k)//2,(h-k)//2
            corners=[e*e+t for t in (a,-a,b,-b)]
            if not all(local_square(w,p) for w in corners for p in (2,3,*ps)):continue
            if not all(inferred_checks(e,h,k)):continue
            assert not all(isqrt(w)**2==w for w in corners)
            print('squarefree center factors, center and two offsets, contents:',ps,e,h,k,gh,gk)
            print('corner entries:',corners)
            return
    print('no survivors')

if __name__=='__main__': find()
