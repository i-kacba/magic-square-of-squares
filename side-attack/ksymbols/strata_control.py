"""Partial-board lifts independent of the global example's residue classes."""
from itertools import chain, combinations

import experiment as E
from fields import PrecisionError, val_unit


def lift_points(setup,p,rng,repeats,power):
    S=E.hl4
    pr=S.Prime(p,15)
    forms=[("cell",(1,i,j)) for i,j in setup.cells]+[("line",f) for f in S.LINE_FORMS]
    jls=[tuple(setup.cells.index(c) for c in line) for line in setup.lines]
    count=1
    while count<2*power and (p-1)%(2*count)==0:
        count*=2
    scales=[pow(pr.nonsq,j,p) for j in range(count)]
    for (kf,f),(kg,g) in combinations(forms,2):
        pt=(f[1]*g[2]-f[2]*g[1],f[2]*g[0]-f[0]*g[2],f[0]*g[1]-f[1]*g[0])
        if not any(x%p for x in pt):
            continue
        for sc in scales:
            res=tuple(x*sc%p for x in pt)
            if square_residue(res,setup.cells,pr):
                for _ in range(repeats+6):
                    yield S.lift_two(pr,res,f,kf,g,kg,rng),pr,jls
    for kind,form in forms:
        _,a,b=form
        for q in chain(range(p),[None]):
            if kind=="cell":
                u,v=(0,1) if q is None else (1,q)
                point=(-a*u-b*v,u,v)
            else:
                point=(1,0,0) if q is None else (q,b,-a)
            for sc in scales:
                res=tuple(x*sc%p for x in point)
                if square_residue(res,setup.cells,pr):
                    for _ in range(repeats):
                        yield S.lift_one(pr,res,form,kind,rng),pr,jls


def square_residue(vec,cells,pr):
    p=pr.p
    m,a,b=vec
    return all(not (d:=(m+i*a+j*b)%p) or pr.isq[d] for i,j in cells)


def rows(setup,p,rng,repeats=4,power=2):
    for vec,pr,jls in lift_points(setup,p,rng,repeats,power):
        if vec is None:
            continue
        k=pr.K
        m,a,b=vec
        base=[]
        for i,j in setup.cells:
            vu=pr.val_unit(m+i*a+j*b,pr.K)
            if vu is None:
                break
            v,u=vu
            if v&1 or not pr.isq[u%p]:
                break
            base.append(p**(v//2)*pr.usqrt(u,pr.K-v))
            k=min(k,pr.K-v//2)
        if len(base)!=len(setup.cells):
            continue
        for pat in range(1<<len(base)):
            roots=[-r if pat>>j&1 else r for j,r in enumerate(base)]
            rho=[]
            rk=k
            for (x,w,y),d in zip(jls,setup.dcls):
                dval,dunit=val_unit(d,p)
                g=(2*roots[w]+roots[x]+roots[y])%p**k
                if not g:
                    break
                gv,gu=val_unit(g,p)
                if gv<dval or (gv-dval)&1 or k-gv<3:
                    break
                u=gu*pow(dunit,-1,p**(k-gv))%p**(k-gv)
                if not pr.isq[u%p]:
                    break
                v=(gv-dval)//2
                r=p**v*pr.usqrt(u,k-gv)
                rho.append(r if rng.getrandbits(1) else -r)
                rk=min(rk,k-gv+v)
            if len(rho)==len(jls):
                try:
                    row=setup.odd_row(setup.gens(dict(zip(setup.cells,roots)),rho),p,rk)
                except PrecisionError:
                    continue
                if row:
                    yield row
