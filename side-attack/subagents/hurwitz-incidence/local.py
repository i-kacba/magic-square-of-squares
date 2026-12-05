"""Local sign classes, valuation census, and a CRT stress test at four primes."""
from itertools import product,combinations
from math import isqrt,prod
from census import offsets

SIGNS=tuple(product((1,-1),repeat=2))


def signed(v):
    a,b,c=v
    return tuple(a+s*b+t*c for s,t in SIGNS)


def vp(x,p):
    if not x: raise ValueError('zero has infinite valuation')
    v=0
    while x%p==0: v+=1;x//=p
    return v


def sqrt_unit(a,p,depth):
    r=next(x for x in range(1,p) if (x*x-a)%p==0)
    q=p
    for _ in range(1,depth):
        r+=q*((a-r*r)//q*pow(2*r,-1,p)%p);q*=p
    assert (r*r-a)%q==0
    return r


def crt_example():
    ps=[73,97,193,241];e=prod(ps); ds=(1,3,4,-2)
    results=[]
    for p,(s,t) in zip(ps,SIGNS):
        q=p**5;h=sqrt_unit(-1,p,5); roots={}
        for d,eps in zip(ds,(1,s,-t,-t)):
            x=sqrt_unit(e*e+d,p,5);y=sqrt_unit(e*e-d,p,5)
            if (y-eps*h*x)%p: y=-y
            assert (y-eps*h*x)%p==0
            roots[d]=x;roots[-d]=y
        pairlabels=[]
        for line in ((1,3,-4),(1,-3,2)):
            # scalar products are independent of which member of a pair is first.
            # To arrange the chosen labels numerically, the second line uses
            # the same products but its transverse orientation reverses at b.
            T=signed(tuple(roots[d]*roots[-d] for d in line))
            good=[SIGNS[j] for j,tval in enumerate(T) if tval%p**4==0]
            assert len(good)==1
            pairlabels.append(good[0])
        print('CRT',p,'two outer labels',pairlabels)
        results.append(pairlabels)
    assert all(len({row[j] for row in results})==4 for j in (0,1))


def singular_example():
    p=73;k=2;e=p**k;m=e*e;depth=4*k+2
    for r in range(k+1):
        for u in range(1,p):
            c=(p**r*u)**2-m
            if c==0 or (m-c)==0: continue
            for b in range(1,p):
                ds3=(c,b,-b-c)
                if len({abs(d) for d in ds3})!=3: continue
                if any(d%p==0 for d in ds3[1:]): continue
                vals=[]
                for d in ds3:
                    pair=(m-d,m+d)
                    if not all(pair): break
                    if any(vp(x,p)%2 or pow((x//p**vp(x,p))%p,(p-1)//2,p)!=1
                           for x in pair): break
                    z=prod(pair)
                    v=vp(z,p)
                    if v%2 or pow((z//p**v)%p,(p-1)//2,p)!=1: break
                    vals.append(p**(v//2)*sqrt_unit(z//p**v,p,depth))
                if len(vals)!=3:continue
                ts=signed(vals); vs=sorted(min(vp(z,p),depth) if z else depth for z in ts)
                if r: assert vs==[0,0,2*r,4*k-2*r]
                else: assert vs[:3]==[0,0,0] and vs[-1]>=4*k
                print('local valuations',p,k,r,ds3,vs)
                break
            else: continue
            break
        else: raise AssertionError('no representative')


def sieve_family(fams):
    n=passed=0; sample=None
    for factors in fams:
        e, ds=offsets(factors); m=e*e
        roots={d:isqrt((m-d)*(m+d)) for d in ds}
        for ds3 in combinations(ds,3):
            if any(sum(d%p==0 for d in ds3)>=2 for p,k in factors):continue
            n+=1
            T=signed([roots[d] for d in ds3]); H=prod(signed(ds3))
            assert prod(T)==H+m*m*(2*sum(x*x for x in ds3)-3*m*m)
            if H%m**2:continue
            good=set(SIGNS)
            for p,k in factors:
                d=next((x for x in ds3 if x%p==0),None)
                vals=[vp(t,p) for t in T]
                if d is None:
                    if sorted(vals)[:3]!=[0,0,0] or max(vals)<4*k: break
                else:
                    r=min(k,vp(m+d,p)//2)
                    if sorted(vals)!=[0,0,2*r,4*k-2*r]: break
                good={s for s,j in zip(SIGNS,vals) if j>=2*k} & good
            else:
                if not good:
                    passed+=1
                    if sample is None: sample=(e,sorted(ds3),T)
    print('relaxation: locally primitive triples, survivors, example',n,passed,sample)


if __name__=='__main__':
    crt_example()
    singular_example()
    ps=(5,13,17,29,37,41,53,61)
    sieve_family(tuple((p,1) for p in f) for f in combinations(ps,3))
    sieve_family(tuple(zip(f,(2,2,1))) for f in combinations(ps,3))
    sieve_family(tuple((p,1) for p in f) for f in
                 [(5,13,17,29),(5,13,17,29,37),(73,97,193,241)])
