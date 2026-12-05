"""Joint projective residue sieve for the other primitive triangle at height 34225."""
from math import gcd
from itertools import product


def divisors(primes):
    out = [1]
    for p in primes:
        out += [p*k for k in out]
    return out


def complement(d, k):
    return d*k//gcd(d,k)**2


def factors(m,n):
    return [(a*m)**2-(b*n)**2 for a,b in [(11,8),(8,11),(19,3),(3,19)]]


def charts(p,N):
    yield from ((t,1) for t in range(N))
    yield from ((1,t) for t in range(0,N,p))


def main():
    primes = [5,7,17,37,233]
    twists = {d for d in divisors(primes) if d%8 in (1,7)}
    for p,N in [(5,625)]:
        sq = {j*j%N for j in range(N)}
        rows = [factors(m,n) for m,n in charts(p,N)]
        twists = {d for d in twists if any(d*a*b%N in sq and d*c*f%N in sq for a,b,c,f in rows)}
        print("twists",N,sorted(twists),flush=True)
    assert twists == {1,7,17,119,233,1631,3961,27727}
    candidates = {}
    for d in sorted(twists):
        dp = [p for p in primes if d%p==0]
        left = divisors(sorted(set(dp+[3,5,19,37])))
        right = divisors(sorted(set(dp+[2,5,11,37])))
        candidates[d] = set(product(left,right))
    for p,N in [(2,32),(3,9),(5,25),(7,7),(11,11),(13,13),(17,17),(19,19),(41,41),(37,1369)]:
        sq = {i*i%N for i in range(N)}
        for d, pairs in candidates.items():
            left = {l for l,_ in pairs}
            right = {r for _,r in pairs}
            classes = left | right | {complement(d,k) for k in left|right}
            masks = {k:{k*z%N for z in sq} for k in classes}
            found = set()
            for m,n in charts(p,N):
                a,b,c,f = [x%N for x in factors(m,n)]
                ls=[l for l in left if a in masks[l] and b in masks[complement(d,l)]]
                rs=[r for r in right if c in masks[r] and f in masks[complement(d,r)]]
                found.update(product(ls,rs))
            pairs.intersection_update(found)
        print("classes",N,{d:(sorted(v) if len(v)<4 else len(v)) for d,v in candidates.items() if v},flush=True)
    assert {(d,l,r) for d,rows in candidates.items() for l,r in rows} == {(1,1,1),(27727,43105,2035)}
    for d, pairs in candidates.items():
        for l,r in sorted(pairs):
            print("row",d,l,complement(d,l),r,complement(d,r))

if __name__=="__main__":
    main()
