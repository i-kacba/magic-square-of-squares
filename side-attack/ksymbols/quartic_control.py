"""Cross-check quartic Hilbert symbols and Z/4 span on independent controls."""
from itertools import combinations, product
from math import isqrt
import random

import experiment as E
from fields import I, prime_factors
from hilbert_control import PROG, squarefree_part
from control import ControlSetup
from strata_control import rows
from quartic_run import SHIFT
import quartic as K


def span_check():
    rng=random.Random(12)
    full=list(product(range(16),repeat=2))
    for _ in range(80):
        basis=rng.sample(full,rng.randrange(1,6))
        S=K.Howell()
        group={(0,0)}
        for v in basis:
            S.add(v)
            group={K.add(a,K.mul(c,v)) for a in group for c in range(4)}
        for x in full:
            assert (S.nf(x)==(0,0))==(x in group)
            assert all(S.nf(K.add(x,g))==S.nf(x) for g in basis)
        a,b=S.rank()
        assert 4**a*2**b==len(group)
    print("Z/4 echelon form agrees with brute-force quotient on 80 groups",flush=True)


class QuarticSetup(ControlSetup):
    def odd_row(self, vals, p, k):
        a,b=K.symbol_row(vals[1],p,k)
        q=self.layout.combine(vals,p,k)
        return a,b | (q<<SHIFT)


def control(name, board, cells, try_span=False):
    m,a,b=board
    roots={c:isqrt(m+c[0]*a+c[1]*b) for c in cells}
    assert all(r*r==m+i*a+j*b for (i,j),r in roots.items())
    lines=[line for line in PROG if all(c in roots for c in line)]
    gs=[2*roots[w]+roots[x]+roots[y] for x,w,y in lines]
    rho=[isqrt(g//squarefree_part(g)) for g in gs]
    pairs=list(combinations(cells,2))
    rats=[-1,2,3]+list(roots.values())+[v for c,d in pairs for v in
                                      (roots[c]+roots[d],roots[c]-roots[d])]+rho
    vals=E.generators(rats,roots,lines)[1]
    primes=sorted({p for u in vals for p in prime_factors(I.norm(u))}|{2,3})
    r=(0,0)
    for p in primes:
        row=K.symbol_row(vals,p,20)
        assert row[0]==E.coordinate_row(I,vals,p,20,0)
        r=K.add(r,row)
    assert r==(0,0)
    print(name,"quartic product formula and reduction to quadratic OK",flush=True)
    if try_span:
        S=QuarticSetup(cells,lines,[squarefree_part(g) for g in gs])
        vals=S.gens(roots,rho)
        W=K.Howell()
        rng=random.Random(137)
        for p in (p for p in primes if p>=5):
            direct=S.odd_row(vals,p,18)
            if W.nf(direct)==(0,0):
                continue
            for row in rows(S,p,rng,repeats=16,power=4):
                W.add(row)
                if W.nf(direct)==(0,0):
                    break
        missing=[p for p in primes if p>=5 and W.nf(S.odd_row(vals,p,18))!=(0,0)]
        for p in missing:
            direct=S.odd_row(vals,p,18)
            for row in rows(S,p,rng,repeats=96,power=4):
                W.add(row)
                if W.nf(direct)==(0,0):
                    break
        missing=[p for p in primes if p>=5 and W.nf(S.odd_row(vals,p,18))!=(0,0)]
        print(name,"quartic independent-stratum control",W.rank(),"missing",missing,flush=True)
        for p in missing:
            for row in S.nearby_rows(rng,p,board,roots):
                W.add(row)
        assert all(W.nf(S.odd_row(vals,p,18))==(0,0) for p in missing)
        if missing:
            print(name,"quartic residue-neighbourhood control",W.rank(),"missing []",flush=True)


if __name__=="__main__":
    import sys
    try_span="--span" in sys.argv
    span_check()
    control("Cross",(65**2,2016,3696),[(0,0),(-1,0),(1,0),(0,-1),(0,1)],try_span)
    control("Bremner",(425**2,-41496,138600),[(0,0),(1,0),(0,1),(-1,-1),(1,-1),(0,-1),(1,1)],try_span)
