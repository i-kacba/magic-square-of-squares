"""Global product formulas, projection formula and sampled partial-board controls."""
import itertools
from math import isqrt
import random

import experiment as E
from fields import C,I,Q,R,integer_dyadic,prime_factors,val_unit
from hilbert_control import Setup, PROG, squarefree_part
from hilbert_laws2 import padic_sqrt


def bit(field, a, b, p, k=18):
    return int(bool(E.coordinate_row(field, [a,b], p,k,0)))


def projection_controls():
    rng = random.Random(1729)
    for field in E.FIELDS:
        field.initialize()
    for _ in range(512):
        a,b = (rng.choice([k for k in range(-255,256) if k]) for _ in range(2))
        assert bit(Q,(a,),(b,),2) == integer_dyadic(a,b)
        assert all(not bit(field,field.rat(a),field.rat(b),2) for field in (I,R,C))
        i = tuple(rng.randrange(-40, 41) for _ in range(2))
        r = tuple(rng.randrange(-40, 41) for _ in range(2))
        c = tuple(rng.randrange(-40, 41) for _ in range(4))
        if not (any(i) and any(r) and any(c)):
            continue
        ii = (i[0],0,i[1],0)
        rr = (r[0],r[1],0,-r[1])
        for p in (0,2,3,5,7,17,31,41):
            for field,v in ((I,i),(R,r),(C,c)):
                assert bit(field,field.rat(a),v,p) == bit(Q,(a,),(field.norm(v),),p)
            assert bit(C,ii,rr,p) == bit(Q,(I.norm(i),),(R.norm(r),),p)
            assert bit(C,ii,C.rat(a),p) == bit(C,rr,C.rat(a),p) == 0
    print("Q2 formula and quadratic/cyclotomic projection identities OK",flush=True)


def check_line_identities():
    for r,s in itertools.product(range(1,11),repeat=2):
        a,b,w=r*r-s*s,2*r*s,r*r+s*s
        for t,(x,y) in enumerate(((a-b,a+b),(a+b,b-a))):
            rho=2*r if not t else r+s
            g=2*w+x+y
            assert g == (1<<t)*rho*rho
            (z,zbar), hs = E.line_values({0:x,1:w,2:y},[(0,1,2)])
            assert I.mul(z,zbar) == (4*w*g,0)
            assert R.norm(hs[0])==4*x*g and R.norm(hs[2])==4*y*g
            phase=(1,-1) if t else (1,1)
            assert I.mul(phase,I.mul((r,s),(r,s)))==(x,y)
            X,Y=(s,r) if t else (r,s)
            assert R.mul((1,-1),R.mul((X-Y,-Y),(X-Y,-Y)))==(y,-w)
            zr=((r+s),s-r) if t else (r,s)
            assert z == tuple(2*rho*c for c in zr)
            for flip_x in (True,False):
                xx,yy=(-x,y) if flip_x else (x,-y)
                other=y if flip_x else x
                rho1,rem=divmod(w+other,rho)
                assert rem==0 and 2*w+xx+yy==(2>>t)*rho1*rho1
                (zz,_),hh=E.line_values({0:xx,1:w,2:yy},[(0,1,2)])
                phase=(1,1) if flip_x else (1,-1)
                assert tuple((1<<t)*rho*v for v in zz)==tuple(rho1*v for v in I.mul(phase,zbar))
                lhs=(0,2) if flip_x else (2,0)
                flipped,unflipped=lhs
                assert tuple((1<<t)*rho*v for v in hh[flipped])==tuple(
                    rho1*v for v in R.mul((0,-1),hs[flipped]))
                assert tuple((1<<t)*rho*v for v in hh[unflipped])==tuple(
                    rho1*v for v in R.mul((2,1),hs[unflipped+1]))

    print("type 0 and type 1 line identities OK",flush=True)


class ControlSetup(Setup):
    def __init__(self, cells, lines, dcls):
        super().__init__(cells, lines, dcls)
        self.layout = E.Layout(self.n, lines)

    def gens(self, roots, rho):
        return E.generators(super().gens(roots,rho),roots,self.lines)

    def odd_row(self, vals, p, prec):
        try:
            return self.layout.combine(vals,p,prec)
        except E.PrecisionError:
            return None

    def nearby_rows(self, rng, p, board, roots):
        """Independent random lifts in a stratum neighbourhood of the control."""
        k=26
        P=p**k
        for _ in range(6):
            m,a,b = (u+p**9*rng.randrange(p**3) for u in board)
            lifted={}
            for c in self.cells:
                u=(m+c[0]*a+c[1]*b)%P
                v,unit=val_unit(u,p)
                assert v%2==0
                x=p**(v//2)*padic_sqrt(unit,p,k-v)
                agreement=p**min(6,9-v//2)
                if (x-roots[c])%agreement:
                    x=-x
                assert (x-roots[c])%agreement==0
                lifted[c]=x
            rho=[]
            for (x,w,y),d in zip(self.lines,self.dcls):
                g=(2*lifted[w]+lifted[x]+lifted[y])%P
                dv,du=val_unit(d,p)
                gv,gu=val_unit(g,p)
                assert gv>=dv and (gv-dv)%2==0
                h=p**((gv-dv)//2)*padic_sqrt(gu*pow(du,-1,p**(k-gv)),p,k-gv)
                orig=isqrt((2*roots[w]+roots[x]+roots[y])//d)
                if (h-orig)%p**5:
                    h=-h
                rho.append(h)
            yield self.odd_row(self.gens(lifted,rho),p,17)


def control(name, board, cells, count):
    m,a,b=board
    roots={c:isqrt(m+c[0]*a+c[1]*b) for c in cells}
    assert all(r*r==m+i*a+j*b for (i,j),r in roots.items())
    lines=[line for line in PROG if all(c in roots for c in line)]
    gs=[2*roots[w]+roots[x]+roots[y] for x,w,y in lines]
    dcls=[squarefree_part(g) for g in gs]
    rho=[isqrt(g//d) for g,d in zip(gs,dcls)]
    S=ControlSetup(cells,lines,dcls)
    groups=S.gens(roots,rho)
    norms=[F.norm(u) for F,vs in zip(E.FIELDS,groups) for u in vs]
    primes=sorted(set(itertools.chain.from_iterable(map(prime_factors,norms))) | {2,3})
    exact={p:S.layout.combine(groups,p,20) for p in [0]+primes}
    total=0
    for row in exact.values():
        total ^= row
    assert total==0
    print(f"{name} d={dcls}: product formula OK in all coordinates, primes {primes}",flush=True)
    rng=random.Random(23)
    span=E.Span()
    if count:
        for p in sorted(set(primes+[5,7,11,13,17,19,23,29,31,41,73])-{2,3}):
            for row in S.local_rows(p,count,rng,budget=15000):
                if row:
                    span.add(row)
        missing=[p for p in primes if p>=5 and span.reduce(exact[p])]
        print(f"  untargeted rank={span.rank()}, actual rows outside span={missing}",flush=True)
    from strata_control import rows
    for p in primes:
        if p<5 or not span.reduce(exact[p]):
            continue
        for row in rows(S,p,rng):
            span.add(row)
            if not span.reduce(exact[p]):
                break
    missing=[p for p in primes if p>=5 and span.reduce(exact[p])]
    for p in missing:
        for row in rows(S,p,rng,repeats=24):
            span.add(row)
            if not span.reduce(exact[p]):
                break
    missing=[p for p in primes if p>=5 and span.reduce(exact[p])]
    print(f"  strata sampled independently: rank={span.rank()}, actual rows outside span={missing}",flush=True)
    for p in missing:
        for row in S.nearby_rows(rng,p,board,roots):
            if row:
                span.add(row)
    still_missing=[p for p in primes if p>=5 and span.reduce(exact[p])]
    assert not still_missing,still_missing
    if missing:
        print(f"  residue-neighbourhood control rank={span.rank()}, actual rows outside span={still_missing}",flush=True)



if __name__=="__main__":
    import sys
    projection_controls()
    check_line_identities()
    count=int(sys.argv[1]) if len(sys.argv)>1 else 12
    control("Cross",(65**2,2016,3696),[(0,0),(-1,0),(1,0),(0,-1),(0,1)],count)
    control("Bremner",(425**2,-41496,138600),[(0,0),(1,0),(0,1),(-1,-1),(1,-1),(0,-1),(1,1)],count)
