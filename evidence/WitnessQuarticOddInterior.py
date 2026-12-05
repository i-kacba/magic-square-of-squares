"""Symbolic and exact point recovery for p^4*q*r with one odd index."""
from collections import Counter, defaultdict
from itertools import product
from fractions import Fraction
from math import gcd

from sympy import Poly, Symbol, ZZ
from sympy.polys.rings import ring

import WitnessResidualFourBlock as rb
from WitnessCubedTwoFree import SIGNS, power, words, form, reconstruct

R,u = ring('u',ZZ)
ORDER = tuple(range(4))


def parts(z):
    return tuple(rb.mul(power(z,i),power(rb.star(z),8-i)) for i in range(9))


def all_layouts():
    for j,k in product(ORDER,(5,7)):
        for e in product((0,8),repeat=3):
            idx = (*e[:j],k,*e[j:])
            for mask in SIGNS:
                if len(set(zip(idx,mask)))<4:
                    continue
                for sig in SIGNS:
                    yield idx,mask,sig


def normalized_layout(idx,mask,sig):
    j = next(j for j,k in enumerate(idx) if k not in (0,8))
    if idx[j]<4:
        idx = tuple(8-k for k in idx)
    return idx,tuple(k*mask[0] for k in mask),tuple(k*sig[0] for k in sig)


def moves(layout):
    idx,mask,sig = layout
    for p,s in (((1,0,2,3),(1,1,1,-1)),((0,1,3,2),(1,-1,1,1))):
        yield normalized_layout(tuple(idx[j] for j in p),tuple(mask[j] for j in p),
                                tuple(c*sig[j] for c,j in zip(s,p)))
    yield normalized_layout(tuple(i if m==1 else 8-i for i,m in zip(idx,mask)),mask,
                            tuple(k*m for k,m in zip(sig,mask)))


def orbits():
    full = set(all_layouts())
    unseen = set(full)
    result = []
    while unseen:
        rep = min(unseen)
        todo = [rep]
        orb = {rep}
        while todo:
            for nxt in moves(todo.pop()):
                if nxt not in orb:
                    orb.add(nxt)
                    todo.append(nxt)
        assert orb<=unseen and orb<=full
        unseen.difference_update(orb)
        result.append((rep,orb))
    print('LAYOUTS',len(full),'orbits',len(result),'sizes',dict(sorted(Counter(len(o) for _,o in result).items())),flush=True)
    return result


def root_set(f):
    assert f
    return {Fraction(int(a.p),int(a.q)) for a in Poly.from_dict(f.as_expr_dict(),Symbol('u'),domain=ZZ).ground_roots()}


def primitive_form(f):
    g = f[0].gcd(f[1]).gcd(f[2])
    assert g
    out = tuple(c.exquo(g) for c in f)
    if next(c.LC for c in out if c)<0:
        out = tuple(-c for c in out)
    return g,out


def square_core(delta):
    c,fs = delta.factor_list()
    abs_c = abs(c)
    from sympy import factorint
    k = (1 if c>0 else -1)
    for p,m in factorint(abs_c).items():
        if m%2:
            k *= int(p)
    g = R(k)
    for f,m in fs:
        if m%2:
            g *= f
    return g,fs


def pullback(f):
    d = f.degree()
    return sum(c*(2*u)**j*(1-u*u)**(d-j) for (j,),c in f.items())


def local_genus(core):
    if core.degree()<=0:
        return None
    return (core.degree()-1)//2


def real_branch(layout, quad):
    A,B,_ = quad
    b0 = B.get((0,),0)
    if A.get((0,),0) or not b0:
        return None
    idx,mask,signs = layout
    v = Fraction(-A.get((1,),0),b0)
    slopes = [2*k-8+m*v for k,m in zip(idx,mask)]
    f0 = signs[2]-signs[0]-signs[1]
    w = -(signs[2]*slopes[2]-signs[0]*slopes[0]-signs[1]*slopes[1])/f0
    offsets = tuple(s*(q+w) for s,q in zip(signs,slopes))
    assert offsets[2]==offsets[0]+offsets[1] and offsets[3]==offsets[0]-offsets[1]
    if 0 not in offsets and len(set(map(abs,offsets)))==4:
        return v,w,offsets
    return None


def symbolic(emit=True):
    pivots = parts((R.one,u))
    records = []
    stats = Counter()
    exceptional = defaultdict(set)
    for idx,(rep,orb) in enumerate(orbits()):
        ix,mask,signs = rep
        j = next(j for j,k in enumerate(ix) if k not in (0,8))
        kind = ('corner' if j<2 else 'edge',ix[j]-4)
        g,(A,B,C) = primitive_form(form(tuple(pivots[i] for i in ix),mask,signs))
        D = B*B-4*A*C
        core = square_core(D)[0] if D else R.one
        cover = square_core(pullback(D))[0] if D else R.one
        roots = root_set(g)
        tangencies = root_set(D) if D else set()
        exceptions = roots|tangencies
        if A:
            exceptions |= root_set(A)
        exceptional['content'].update(roots)
        exceptional['tangent'].update(tangencies)
        if A:
            exceptional['degree drop'].update(root_set(A))
        stats[kind,core.degree(),cover.degree()] += 1
        records.append((idx,rep,orb,kind,(A,B,C),D,core,cover))
        if emit:
            print('CURVE',idx,kind,len(orb),'layout',rep,'base',core.degree(),'lift',cover.degree(),
                  'content roots',tuple(sorted(roots)),'exceptional',tuple(sorted(exceptions)),
                  'identity discriminant',not D,'content',g,'core',core,flush=True)
    if emit:
        by_core = Counter((tuple(sorted(core.items())),tuple(sorted(cover.items())))
                          for _,_,_,_,_,_,core,cover in records)
        print('SQUARE CLASSES',len(by_core), 'multiplicities',dict(sorted(Counter(by_core.values()).items())))
        for i,layout,_,kind,quad,_,_,cover in records:
            branch = real_branch(layout,quad)
            if branch:
                print('REAL',i,kind,'lift genus',local_genus(cover),'v,w,offsets',branch)
    print('PROFILES',sorted(stats.items()),flush=True)
    print('EXCEPTIONS',{k:sorted(v) for k,v in exceptional.items()},flush=True)
    return records


if __name__=='__main__':
    symbolic()
