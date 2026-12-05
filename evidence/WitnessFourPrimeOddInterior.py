"""Rank-four Gaussian layouts at a centre p^2*q*r*s, with one odd p index."""
from collections import Counter
from itertools import combinations, product
from math import isqrt

from sympy import isprime

import WitnessResidualFourBlock as rb
from WitnessCubedTwoFree import SIGNS, form, power, reconstruct, words
from WitnessQuarticOddInterior import R, primitive_form, square_core, u
from WitnessQuarticOddInteriorSearch import completions, split_generators

ORDER = (0, 1, 2, 3)
REFLECTIONS = (((1,0,2,3),(1,1,1,-1)), ((0,1,3,2),(1,-1,1,1)))
CENTRES = ((7,2),(7,-2),(8,3),(8,-3))


def rank_det(rows):
    a,b,c = (tuple(row[j]-row[0] for j in (1,2,3)) for row in rows[:3])
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3])
               for i in range(3))


def normalize(rows, signs):
    orient = rows[3]
    p,q,r,s = (tuple(a*b for a,b in zip(row,orient)) for row in rows)
    eta = next(x for x in p if abs(x)==1)
    signs = tuple(a*b for a,b in zip(signs,orient))
    return ((tuple(x*eta for x in p),tuple(x*q[0] for x in q),
             tuple(x*r[0] for x in r),s),tuple(x*signs[0] for x in signs))


def moves(layout, free_q):
    rows,signs = layout
    for perm,sgn in REFLECTIONS:
        yield normalize(tuple(tuple(row[j] for j in perm) for row in rows),
                        tuple(s*signs[j] for s,j in zip(sgn,perm)))
    p,q,r,s = rows
    yield normalize((p,q,s,r),signs)
    if free_q:
        yield normalize((p,r,q,s),signs)


def partition(seeds, free_q):
    unseen = set(seeds)
    orbits = []
    while unseen:
        rep = min(unseen)
        todo = [rep]
        orb = {rep}
        while todo:
            for nxt in moves(todo.pop(),free_q):
                if nxt not in orb:
                    orb.add(nxt)
                    todo.append(nxt)
        assert orb <= unseen
        unseen.difference_update(orb)
        orbits.append((rep,orb))
    return orbits


def census():
    full = []
    totals = Counter()
    one = (1,1,1,1)
    for k in ORDER:
        for ext,q,r in product(product((-2,2),repeat=3),SIGNS,SIGNS):
            p = (*ext[:k],1,*ext[k:])
            rows = p,q,r,one
            if len({q,r,one}) != 3:
                totals['proportional simple rows'] += 8
                continue
            if not rank_det(rows):
                totals['other rank loss'] += 8
                continue
            full.extend((rows,signs) for signs in SIGNS)
    totals['rank four'] = len(full)
    marked = partition(full,False)
    unmarked = partition(full,True)
    base_ids = {layout:i for i,(_,orb) in enumerate(unmarked) for layout in orb}
    print('CENSUS',dict(totals),'unmarked',len(unmarked),
          'marked',len(marked),'marked sizes',dict(Counter(len(o) for _,o in marked)),
          'unmarked sizes',dict(Counter(len(o) for _,o in unmarked)),flush=True)
    return [(layout,len(orb),base_ids[layout]) for layout,orb in marked]


def p_parts(P):
    return {j:rb.mul(power(P,2*(j+2)),power(rb.star(P),2*(2-j)))
            for j in (-2,-1,1,2)}


def coeffs(p_parts, p, qmask, qfourth):
    return tuple(rb.mul(p_parts[j],qfourth if m==1 else rb.star(qfourth))
                 for j,m in zip(p,qmask))


def switched(coeff, mask, signs):
    return (tuple(c if m==1 else rb.star(c) for c,m in zip(coeff,mask)),
            mask,tuple(s*m for s,m in zip(signs,mask)))


def recover(pgen,qgen,layout,stats,meta,include_control=False):
    p,q,r,_ = layout[0]
    signs = layout[1]
    pnorm,qnorm = rb.norm(pgen),rb.norm(qgen)
    coeff = coeffs(p_parts(pgen),p,q,rb.fourth(qgen))
    quadratic = form(coeff,r,signs)
    directions = rb.rational_directions(*quadratic)
    if directions is None:
        stats['first determinant identically zero'] += 1
        coeff,r,signs = switched(coeff,r,signs)
        quadratic = form(coeff,r,signs)
        directions = rb.rational_directions(*quadratic)
    if directions is None:
        raise AssertionError(('double identity',pgen,qgen,layout))
    if not directions:
        return
    stats['rational fibre'] += 1
    stats['rational directions'] += len(directions)
    if stats['rational fibre']<=4:
        print('RATIONAL',meta,pgen,qgen,quadratic,directions,flush=True)
    for direction in directions:
        for z,rnorm,w,snorm in completions(coeff,r,signs,direction,stats):
            grid,roots = reconstruct(coeff,r,signs,z,w,pnorm**2*qnorm*rnorm*snorm)
            print('GRID',meta,pgen,qgen,'norms',(pnorm,qnorm,rnorm,snorm),
                  'direction',direction,'fourth powers',z,w,'roots',roots,'grid',grid,flush=True)
            if min(grid)>0 and len(set(grid))==9:
                print('FULL',meta,pgen,qgen,layout,grid,flush=True)
                raise SystemExit(90)
            stats['degenerate grids'] += 1
            if include_control:
                yield z,w,grid,roots


def control():
    rows = ((1,-2,-2,2),(1,1,-1,1),(1,-1,1,1),(1,1,1,1))
    layout = rows,(1,1,1,1)
    assert rank_det(rows)
    P,Q,R,S = (2,1),(2,-1),(2,-1),(2,1)
    stats = Counter()
    got = list(recover(P,Q,layout,stats,'control',True))
    assert any(z==rb.fourth(R) and w==rb.fourth(S) and min(grid)>0
               and len(set(grid))==3 for z,w,grid,_ in got)
    print('CONTROL',layout,'rank determinant',rank_det(rows),'stats',dict(stats),flush=True)


def edge_layout(layout):
    return next(i for i,j in enumerate(layout[0][0]) if j==1)>=2


def edge_allowed(pnorm,layout):
    return not edge_layout(layout) or any(pow(x,(pnorm-1)//4,pnorm)==1 for x in (2,-2))


def fibre(pgen,layout):
    p,q,r,_ = layout[0]
    signs = layout[1]
    coeff = coeffs(p_parts(pgen),p,q,(R.one,u))
    quad = form(coeff,r,signs)
    if not any(quad):
        quad = form(*switched(coeff,r,signs))
    assert any(quad)
    g,(a,b,c) = primitive_form(quad)
    d = b*b-4*a*c
    if not d:
        return (-2,-2),g,d,R.one
    core,_ = square_core(d)
    degree = core.degree()
    if degree==0:
        return (-1,-1),g,d,core
    branch = degree + degree%2
    exceptional = not core.rem(u*u+1)
    lifted = 4*(branch-2*exceptional)
    return (branch//2-1, lifted//2-1),g,d,core


def real_noncolliding(P,Q,layout):
    p,q,r,_ = layout[0]
    signs = layout[1]
    coeff = coeffs(p_parts(P),p,q,rb.fourth(Q))
    quad = form(coeff,r,signs)
    a,b,c = quad
    delta = b*b-4*a*c
    if not c or delta <= 0 or isqrt(delta)**2 == delta:
        return False

    def unscaled(t):
        vs = tuple(rb.scale(z,s) for z,s in zip(words(coeff,r,(1,t)),signs))
        f,_ = rb.signed_errors(vs,ORDER,(1,1,1,1))
        vs = tuple(rb.mul(rb.star(f),v) for v in vs)
        re,im = zip(*vs)
        return re+im+tuple(im[i]+s*im[j] for i,j in combinations(ORDER,2)
                           for s in (-1,1))

    for v0,vm,vp in zip(unscaled(0),unscaled(-1),unscaled(1)):
        k,l,m = 2*v0,vp-vm,vp+vm-2*v0
        if c*k==a*m and c*l==b*m:
            return False
    return True


def experiment(short,deep):
    control()
    reps = census()
    shorts = tuple(split_generators(short))
    profiles = Counter()
    stats = Counter()
    real = []
    for P in CENTRES:
        p = rb.norm(P)
        for i,(layout,size,base) in enumerate(reps):
            if not edge_allowed(p,layout):
                stats['edge orbits rejected at p'] += 1
                continue
            genus,g,d,core = fibre(P,layout)
            profiles[p,genus] += 1
            for Q,q in shorts:
                if p==q:
                    continue
                stats['fixed fibres'] += 1
                list(recover(P,Q,layout,stats,(i,base)))
            # The physical modulo-seven obstruction excludes every p=73 edge.
            if edge_layout(layout):
                continue
            if genus[1]>=0 and (not real or genus[1]<=min(item[0] for item in real)):
                for Q,q in shorts:
                    if p!=q and real_noncolliding(P,Q,layout):
                        real.append((genus[1],genus[0],P,i,Q,base,size))
                        break
    print('PROFILE',sorted(profiles.items()),flush=True)
    print('SHALLOW','max coordinate',short,'signed Q count',len(shorts),dict(stats),flush=True)
    assert real
    choices = sorted(real)
    chosen = choices[0]
    g1,g0,P,i,Q,base,size = chosen
    layout = reps[i][0]
    genus,g,d,core = fibre(P,layout)
    print('SECTION',chosen,'layout',layout,'core',core,'content',g,'discriminant',d,flush=True)
    stats = Counter()
    p = rb.norm(P)
    for Q,q in split_generators(deep):
        if q==p or Q[0]<=short:
            continue
        stats['fixed fibres'] += 1
        list(recover(P,Q,layout,stats,(i,base)))
    print('DEEP',chosen,'range',(short+1,deep),dict(stats),flush=True)


if __name__ == '__main__':
    from sys import argv
    experiment(int(argv[1]),int(argv[2]))

