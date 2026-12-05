"""Exact rational sections for the selected two-interior layout."""
from collections import Counter
from fractions import Fraction
from math import comb, gcd

from sympy import Poly, Symbol, QQ, isprime

from WitnessCubedTwoFree import form, power, reconstruct, words
from WitnessFourPrimeTwoSquared import MODULI, ROWS, SIGNS, coeffs, modular_directions, p_parts, rb, recover
from WitnessFourPrimeCubedOdd import fourth_residues, normal_associate, rational_sqrt
from WitnessQuarticOddInterior import R, primitive_form, pullback, root_set, square_core, u
from WitnessQuarticOddInteriorSearch import coefficients, homogeneous

P = (11,4)


def symbolic(P):
    parts = p_parts(P)
    pp, qq = ROWS[:2]
    cols = tuple(rb.mul(parts[i-2],rb.mul(power((R.one,u),j),power((R.one,-u),4-j)))
                 for i,j in zip(pp,qq))
    g,(a,b,c) = primitive_form(form(cols,ROWS[2],SIGNS))
    delta = b*b-4*a*c
    assert delta
    core,factors = square_core(delta)
    gaussian,_ = square_core(pullback(delta)*((1-u*u) if delta.degree()%2 else 1))
    exceptions = root_set(g)|root_set(delta)|(root_set(a) if a else set())
    print('SECTION',P,'content',g,'factorization',[(str(f),k) for f,k in factors],
          'core',core,'Gaussian lift degree',gaussian.degree(),'exceptions',sorted(exceptions),flush=True)
    return core,exceptions


def anchor(P):
    Q = rb.mul((1,1),power(rb.star(P),4))
    Rgen, Sgen = power(rb.star(P),17), power(P,8)
    Z,W = rb.fourth(Rgen),rb.fourth(Sgen)
    co = coeffs(P,Q,ROWS)
    quad = form(co,ROWS[2],SIGNS)
    dirs = rb.rational_directions(*quad)
    assert dirs is not None and rb.directions(Z) in dirs and len(dirs)==2
    f,h = rb.signed_errors(words(co,ROWS[2],Z),(0,1,2,3),SIGNS)
    assert rb.area(f,h)==0 and rb.mul(W,f)[1]==rb.mul(W,h)[1]==0
    assert (Z,rb.norm(Rgen)) in rb.fourth_roots(rb.directions(Z),Counter(),'anchor R')
    assert (W,rb.norm(Sgen)) in rb.fourth_roots(rb.directions(rb.star(f)),Counter(),'anchor S')
    grid,roots = reconstruct(co,ROWS[2],SIGNS,Z,W,rb.norm(P)**2*rb.norm(Q)**2*
                             rb.norm(Rgen)*rb.norm(Sgen))
    assert min(grid)>0 and len(set(grid))==3
    x,y = rb.sq(Q)
    t = Fraction(y,x)
    print('ANCHOR',P,Q,t,'directions',dirs,'R,S',Rgen,Sgen,
          'square roots',roots,'line sum',sum(grid[:3]),flush=True)
    return t


def sqrt_core(poly, t):
    degree = len(poly)-1
    den = t.denominator
    x = homogeneous(poly,den,t.numerator)*den**(degree%2)
    return rational_sqrt(Fraction(x,den**(degree+degree%2)))


def osculate(poly, t):
    y = sqrt_core(poly,t)
    if y is None or y==0:
        return set()
    degree = len(poly)-1
    n = (degree+1)//2
    tay = [sum(Fraction(poly[j])*comb(j,k)*t**(j-k) for j in range(k,degree+1))
           for k in range(degree+1)]
    series = [y]
    for k in range(1,n+1):
        series.append((tay[k]-sum(series[i]*series[k-i] for i in range(1,k)))/(2*y))
    d = max(degree,2*n)
    rem = [sum(series[i]*series[k-i] for i in range(max(0,k-n),min(k,n)+1))
           -(tay[k] if k<=degree else 0) for k in range(d+1)]
    assert not any(rem[:n+1])
    residual = Poly.from_list(rem[n+1:][::-1],Symbol('v'),domain=QQ)
    if residual.is_zero:
        print('OSCULATION IDENTITY',t,flush=True)
        return set()
    pts = {t+Fraction(int(x.p),int(x.q)) for x in residual.ground_roots() if x}
    assert all(sqrt_core(poly,x) is not None for x in pts)
    print('OSCULATION',t,'degree',residual.degree(),'points',sorted(pts),flush=True)
    return pts


def anchors(poly,height):
    return {Fraction(a,b) for b in range(1,height+1) for a in range(-height,height+1)
            if gcd(a,b)==1 and sqrt_core(poly,Fraction(a,b)) is not None}


def square_lift(t,stats):
    x,y = t.denominator,t.numerator
    n = rb.integer_root(x*x+y*y)
    if n is None:
        stats['norm not a square'] += 1
        return set()
    if n%2==0:
        stats['even norm'] += 1
        return set()
    if not isprime(n):
        stats['not prime norm'] += 1
        return set()
    return {normal_associate(q) for s in (-1,1) for q in rb.gaussian_roots((s*x,s*y),n)
            if gcd(*q)==1}


def experiment(height):
    co = coeffs(P,(53,12),ROWS)
    local = {m:modular_directions(co,m,fourth_residues(m)) for m in MODULI}
    assert all(local.values())
    print('LIVE DIRECTIONS',local,'form mod 43',tuple(t%43 for t in form(co,ROWS[2],SIGNS)),flush=True)
    core,exceptions = symbolic(P)
    t0 = anchor(P)
    poly = coefficients(core)
    assert sqrt_core(poly,t0) is not None
    pts = {t0}
    for flip in (False,True):
        chart = (poly+(0,)*((len(poly)-1)%2))[::-1] if flip else poly
        while len(chart)>1 and chart[-1]==0:
            chart=chart[:-1]
        seeds = anchors(chart,height)
        seeds.add(1/t0 if flip else t0)
        print('SEEDS',flip,'height',height,len(seeds),flush=True)
        candidates = set(seeds)
        for t in sorted(seeds):
            candidates.update(osculate(chart,t))
        pts.update(1/t if flip else t for t in candidates if not flip or t)
    for t in exceptions:
        pts.add(t)
    stats = Counter()
    for t in sorted(pts):
        for Q in square_lift(t,stats):
            if rb.norm(Q)==rb.norm(P):
                stats['same prime'] += 1
                continue
            print('LIFT',t,Q,rb.norm(Q),flush=True)
            list(recover(P,Q,ROWS,SIGNS,stats))
    print('CONSTRUCTED POINTS',sorted(pts),dict(stats),flush=True)


if __name__ == '__main__':
    from sys import argv
    experiment(int(argv[1]))

