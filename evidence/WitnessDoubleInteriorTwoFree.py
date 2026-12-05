"""Eliminate the fourth-power block at p^2*q^2*r with two interior indices."""
from collections import Counter
from itertools import combinations, product
from math import gcd

from sympy import Poly, Symbol, ZZ
from sympy.polys.rings import ring

import WitnessResidualFourBlock as rb
from WitnessCubedTwoFree import power, reconstruct, SIGNS

SMALL = ((13,12),(17,12),(23,8))
MODULI = (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
ORDER = tuple(range(4))
R,X = ring('x',ZZ)


def parts(z):
    return tuple(rb.mul(power(z,i),power(rb.star(z),4-i)) for i in range(5))


def row_patterns():
    for j in ORDER:
        for e in product((0,4),repeat=3):
            yield j,(*e[:j],3,*e[j:])


def layouts():
    for (j,p),(k,q) in product(row_patterns(),repeat=2):
        if len(set(zip(p,q)))==4:
            yield ('same' if j==k else 'different'),p,q


def prepared(pgen):
    ps = parts(rb.sq(pgen))
    qs = parts((X,R.one))
    return {(i,j):rb.mul(ps[i],qs[j]) for i,j in product((0,1,3,4),repeat=2)}


def eliminant(words, signs):
    return rb.area(*rb.signed_errors(words,ORDER,signs))


def normalized(f):
    _,pr = f.primitive()
    return -pr if pr.LC < 0 else pr


def rational_directions(f):
    # f is the Y=1 chart of a degree-eight homogeneous form.
    assert f and f.degree()<=8
    if f.degree()==8:
        for m in MODULI:
            if f.LC%m and not any(f.evaluate(X,t)%m==0 for t in range(m)):
                return (),m
    roots = Poly.from_dict(f.as_expr_dict(),Symbol('x'),domain=ZZ).ground_roots()
    out = [rb.directions((int(x.p),int(x.q))) for x in roots]
    if f.degree()<8:
        out.append((1,0))
    return tuple(out),None


def square_lifts(direction):
    n = rb.integer_root(rb.norm(direction))
    if n is None or n == 1 or n%2==0:
        return ()
    return tuple(sorted({(z,n) for s in (1,-1)
                         for z in rb.gaussian_roots(rb.scale(direction,s),n)
                         if z[0]>0 and z[1]>=0 and gcd(*z)==1}))


def gaussian_words(pgen, q2, ip, iq):
    ps,qs = parts(rb.sq(pgen)),parts(q2)
    return tuple(rb.mul(ps[i],qs[j]) for i,j in zip(ip,iq))


def recover(pgen, p, ip, iq, signs, direction, stats, example):
    lifts = square_lifts(direction)
    if not lifts:
        stats['no odd nonunit Q square'] += 1
        return
    for qgen,n in lifts:
        if n==p or rb.factors(n)!=(n,):
            stats['Q norm equals p' if n==p else 'Q norm not prime'] += 1
            if 'Q' not in example:
                print('REJECTED Q SQUARE',ip,iq,signs,direction,qgen,n,flush=True)
                example.add('Q')
            continue
        stats['Q prime'] += 1
        words = gaussian_words(pgen,rb.sq(qgen),ip,iq)
        f,h = rb.signed_errors(words,ORDER,signs)
        assert f[0]%2 and h[0]%2 and rb.area(f,h)==0
        wdir = rb.directions(rb.star(f))
        print('Q PRIME',pgen,ip,iq,signs,qgen,n,'R direction',wdir,flush=True)
        for w,r in rb.fourth_roots(wdir,stats,'R'):
            if r in (p,n) or rb.factors(r)!=(r,):
                stats['R norm not a fresh prime'] += 1
                continue
            stats['prime completions'] += 1
            grid,roots = reconstruct(words,(1,1,1,1),signs,(1,0),w,p*p*n*n*r)
            if min(grid)>0 and len(set(grid))==9:
                print('FULL',pgen,ip,iq,signs,qgen,w,'center',p*p*n*n*r,'grid',grid,'roots',roots,flush=True)
                raise SystemExit(90)
            stats['colliding or zero grids'] += 1
            print('GRID WITH COLLISION OR ZERO',grid,roots,flush=True)


def scan(pgen, mode):
    p = rb.norm(pgen)
    assert rb.factors(p)==(p,) and p%4==1
    print('FIXED',pgen,'p',p,'p^2',p*p,'mode',mode,flush=True)
    words = prepared(pgen)
    cache = {}
    stats = Counter()
    example = set()
    seen_dirs = {'same':set(),'different':set()}
    for kind,ip,iq in layouts():
        if mode not in ('both',kind):
            continue
        ww = tuple(words[i,j] for i,j in zip(ip,iq))
        for signs in SIGNS:
            stats[kind+' forms'] += 1
            f = eliminant(ww,signs)
            if not f:
                raise AssertionError(('identity in a retained layout',pgen,ip,iq,signs))
            f = normalized(f)
            if f not in cache:
                cache[f] = rational_directions(f)
            dirs,mod = cache[f]
            if mod:
                stats[kind+' mod obstruction'] += 1
            elif not dirs:
                stats[kind+' no rational root after factoring'] += 1
            else:
                stats[kind+' rational forms'] += 1
                for direction in dirs:
                    stats[kind+' rational directions'] += 1
                    seen_dirs[kind].add(direction)
                    recover(pgen,p,ip,iq,signs,direction,stats,example)
    print('PROJECTIVE ROOTS',p,{k:sorted(v) for k,v in seen_dirs.items()},flush=True)
    print('FINAL',p,mode,'unique forms',len(cache),dict(sorted(stats.items())),flush=True)


def large_prime():
    for a,b in product(range(6000,6010),range(1,21)):
        p = rb.norm((a,b))
        if (a+b)%2 and rb.factors(p)==(p,):
            return a,b
    raise AssertionError('large generator list empty')


def control():
    pgen,qgen,rgen = (2,1),(2,1),(3,-4)
    ip,iq = (3,4,0,4),(3,4,4,0)
    signs = (1,1,-1,1)
    words = prepared(pgen)
    f = normalized(eliminant(tuple(words[i,j] for i,j in zip(ip,iq)),signs))
    q2,w = rb.sq(qgen),rb.fourth(rgen)
    d = rb.directions(q2)
    dirs,_ = rational_directions(f)
    assert d in dirs and (qgen,5) in square_lifts(d)
    words = gaussian_words(pgen,q2,ip,iq)
    a,b = rb.signed_errors(words,ORDER,signs)
    assert rb.area(a,b)==0 and rb.mul(a,w)[1]==rb.mul(b,w)[1]==0
    wdir = rb.directions(rb.star(a))
    assert (w,25) in rb.fourth_roots(wdir,Counter(),'R control')
    grid,roots = reconstruct(words,(1,1,1,1),signs,(1,0),w,5**6)
    assert min(grid)>0 and len(set(grid))==3
    print('RECOVERY',ip,iq,signs,'eliminant',f,'directions',dirs,'Q2',q2,'R4',w,'Rdir',wdir,
          'grid',grid,'roots',roots,flush=True)

    words = prepared((1,0))
    ip,iq,signs = (3,0,4,0),(3,4,4,4),(1,1,1,-1)
    ww = tuple(words[i,j] for i,j in zip(ip,iq))
    assert not eliminant(ww,signs) and ww[1]==ww[2]==ww[3]
    print('IDENTITY CONTROL',ip,iq,signs,'three repeated extreme words',flush=True)


if __name__ == '__main__':
    from sys import argv

    if argv[1]=='control':
        control()
    else:
        p = large_prime() if argv[1]=='large' else SMALL[int(argv[1])]
        scan(p,argv[2] if len(argv)>2 else 'both')
