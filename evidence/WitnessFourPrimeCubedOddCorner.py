"""A sign-compatible cubed-center corner, guided by the interior prime."""
from collections import Counter
from math import gcd

from sympy import isprime

from WitnessFourPrimeCubedOdd import (
    fourth_residues, hensel, modular_completion, rank_det, rb, real_noncolliding, recover,
)

P = (6,1)
ROWS = ((0,5,0,0),(1,-1,-1,-1),(1,-1,-1,1),(1,1,1,1))
SIGNS = (1,-1,1,1)


def candidate_generators(p,limit):
    modulus = p*p
    for x in range(2,limit+1):
        if x%modulus==0:
            candidates = range(1,x)
        else:
            candidates = sorted({y for a in {0,x%modulus,(-x)%modulus}
                                 for y in range(a,x,modulus) if y>0})
        for y in candidates:
            if (x+y)%2==0 or gcd(x,y)!=1:
                continue
            q = x*x+y*y
            if q!=p and isprime(q):
                for sign in (-1,1):
                    yield (x,sign*y),q


def experiment(limit):
    p = rb.norm(P)
    assert p==37 and rank_det(ROWS)!=0
    i = hensel(p,-P[0]*pow(P[1],-1,p)%p,lambda t:t*t+1,lambda t:2*t,3)
    print('CORNER P',P,p,'i mod p^3',i,'rank determinant',rank_det(ROWS),flush=True)
    stats = Counter()
    fixture = False
    moduli = (256,3,5,7,11,13,17,19,23,29,31)
    directions = {m:fourth_residues(m) for m in moduli}
    for Q,q in candidate_generators(p,limit):
        assert 2*q>p**4
        stats['prime norm satisfying p^2'] += 1
        x,y = Q
        m = p**3
        U = pow((x+i*y)*pow(x-i*y,-1,m),4,m)
        lead,rem = divmod(U-1,p*p)
        assert rem==0
        lead %= p
        if pow(lead,(p-1)//4,p)!=1:
            continue
        stats['surviving p^3'] += 1
        if not fixture:
            local = {}
            for m in moduli:
                found = modular_completion(Q,m,directions[m],P,ROWS,SIGNS)
                if found is None:
                    stats[f'local fixture rejected modulo {m}'] += 1
                    break
                local[m] = found
            else:
                if real_noncolliding(Q,P,ROWS,SIGNS):
                    fixture = True
                    print('CORNER LOCAL REAL',Q,q,'p^3 residue',lead,'modular directions',
                          local,flush=True)
        list(recover(P,Q,ROWS,SIGNS,stats))
    print('CORNER RESULT','x range',(2,limit),'local and real fixture',fixture,
          dict(stats),flush=True)


if __name__ == '__main__':
    from sys import argv
    experiment(int(argv[1]))

