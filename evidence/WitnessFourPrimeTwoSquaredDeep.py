"""A larger section at P = 11 + 4i, sieved by complete unit residue directions."""
from collections import Counter

from WitnessFourPrimeTwoSquared import (
    ROWS, SIGNS, coeffs, fourth_residues, local_centres, modular_directions,
    real_noncolliding, recover, split_generators,
)

P = (11,4)
MODULI = (256,7,11,19,23,31)


def projective(Q,m):
    x,y = Q
    if m%2==0 and x%2==0:
        x,y = y,-x
    if not x%m:
        return (0,1)
    return 1,y*pow(x,-1,m)%m


def allowed(m):
    if m%2==0:
        charges = ((1,y) for y in range(0,m,2))
    else:
        charges = [(0,1),*((1,y) for y in range(m))]
    R = fourth_residues(m)
    return {Q for Q in charges if modular_directions(coeffs(P,Q,ROWS),m,R) is not None}


def experiment(lower,upper):
    tables = [(m,allowed(m)) for m in MODULI]
    print('PROJECTIVE CLASSES',[(m,len(a)) for m,a in tables],flush=True)
    stats = Counter()
    best = None
    for Q,q in split_generators(upper):
        if Q[0]<=lower or q==137:
            continue
        stats['prime generators'] += 1
        for m,a in tables:
            if projective(Q,m) not in a:
                stats['first residue rejection '+str(m)] += 1
                break
        else:
            stats['external residue survivors'] += 1
            L = local_centres(P,Q)
            if L is None:
                continue
            stats['both interior primes'] += 1
            if best is None and real_noncolliding(coeffs(P,Q,ROWS)):
                best = Q
                print('DEEP REAL',Q,q,L,flush=True)
            list(recover(P,Q,ROWS,SIGNS,stats))
    print('DEEP RESULT',P,'x range',(lower+1,upper),dict(stats),flush=True)


if __name__ == '__main__':
    from sys import argv
    experiment(int(argv[1]),int(argv[2]))

