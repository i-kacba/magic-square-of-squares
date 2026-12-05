"""Check both secondary cubics by their ordinary two-descent squareclasses."""
from math import gcd
from Circle289IndividualDescent import prime_divisors,torsion_classes


def kernels(n):
    values=[1]
    for p in sorted(prime_divisors(n)):
        values += [v*p for v in values]
    return values


def sieve(A,B):
    candidates = {(k,j,k*j//gcd(k,j)**2) for k in kernels(A*B) for j in kernels(A*(A-B))}
    third=set(kernels(B*(A-B)))
    candidates = {c for c in candidates if c[2] in third}
    good=torsion_classes([0,A,B])
    positive = {r[:3] for r in good if min(r)>0}
    print("roots", A, B,"target",sorted(positive),"size",len(candidates),flush=True)
    for p,e in [(2,5),(3,2),(5,2),(7,2),(11,2),(17,1),(19,1),(233,1),(2,6),(17,2),(37,2)]:
        M=p**e
        squares={i*i%M for i in range(M)}
        nonunit={t*t%M for t in range(0,M,p)}
        masks={k:{k*z%M for z in squares} for r in candidates for k in r}
        rows=set()
        for k,j,l in candidates:
            if any((x-A)%M in masks[j] and (x-B)%M in masks[l] for x in masks[k]):
                rows.add((k,j,l))
            elif k%p and any((k-A*q)%M in masks[j] and (k-B*q)%M in masks[l] for q in nonunit):
                rows.add((k,j,l))
        if candidates!=rows: print(M,len(rows),sorted(rows) if len(rows)<10 else "",flush=True)
        candidates=rows
        if candidates==positive: break
    assert candidates == positive
    print("upper-component classes",sorted(candidates),flush=True)


if __name__=="__main__":
    sieve(-8335360,-7947415)
    sieve(-20944,-27727)
