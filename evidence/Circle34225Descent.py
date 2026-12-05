"""Ordinary full rational 2-descent for the two secondary elliptic quotients.
The local squareclass engine is shared with the verified 289 computation.
"""
from Circle289IndividualDescent import enumerate_classes, torsion_classes
from math import gcd,prod

def main():
    for d in [1,185]:
        roots=[0,784*d,44217*d]
        rows=set(enumerate_classes(roots))
        tors=torsion_classes(roots)
        print(d,"rows",sorted(rows),"2-torsion",sorted(tors),flush=True)
        assert rows==tors and len(rows)==4
        bound=0
        for p in (11,19,23,29,31,41,43,47,53,59,61,67,71,73,79):
            if len({r%p for r in roots})!=3:continue
            cnt=[0]*p
            for y in range(p):cnt[y*y%p]+=1
            order=1+sum(cnt[prod(x-r for r in roots)%p] for x in range(p))
            print("good reduction",p,order,flush=True)
            bound=gcd(bound,order)
            if bound==4:break
        assert bound==4
    print("Both cubics have exactly their four rational 2-torsion points.")
if __name__=="__main__":main()
