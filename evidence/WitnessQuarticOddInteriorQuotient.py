"""Rational points on a genus-three quotient and exact lifts to the four offsets."""
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

from sympy import isprime

from WitnessQuarticOddInterior import R, form, orbits, parts, primitive_form, rb, reconstruct, square_core, u
from WitnessQuarticOddInteriorSearch import coefficients, completions, homogeneous


def rational_sqrt(x):
    if x < 0:
        return None
    a,b = isqrt(x.numerator),isqrt(x.denominator)
    return Fraction(a,b) if a*a==x.numerator and b*b==x.denominator else None


def quotient():
    layout,_ = orbits()[188]
    assert layout == ((7,8,0,8),(1,1,-1,-1),(1,-1,-1,-1))
    idx,mask,signs = layout
    pivots = parts((R.one,u))
    _,(A,B,C) = primitive_form(form(tuple(pivots[i] for i in idx),mask,signs))
    core,_ = square_core(B*B-4*A*C)
    coeff = coefficients(core)
    assert len(coeff)==29 and coeff==coeff[::-1] and not any(coeff[1::2])
    f = R(coeff[14])
    lower, upper = R(2),u
    for j in range(1,8):
        f += coeff[14+2*j]*upper
        lower,upper = upper,u*upper-lower
    qcoeff = coefficients(f)
    # Verify P(u)=u^14 f(u^2+u^-2) without dividing polynomials.
    lifted = sum(c*u**(14-2*j)*(u**4+1)**j for j,c in enumerate(qcoeff))
    assert lifted == core
    assert f.degree()==7 and f.gcd(f.diff(u))==R.one
    print('QUOTIENT',layout,'H',f,flush=True)
    return layout,qcoeff


def table(coeff, mod):
    squares = {i*i % mod for i in range(mod)}
    return [[den*homogeneous(coeff,den,num)%mod in squares
             for num in range(mod)] for den in range(mod)]


def lift(layout, t, stats):
    discriminant = rational_sqrt(t*t-4)
    if discriminant is None:
        stats['fails reciprocal lift'] += 1
        return
    idx,mask,signs = layout
    for u2 in {(t+discriminant)/2,(t-discriminant)/2}:
        slope = rational_sqrt(u2)
        if slope is None:
            stats['fails slope square'] += 1
            continue
        radius = rational_sqrt(1+u2)
        if radius is None:
            stats['fails Gaussian square chart'] += 1
            continue
        for sign in (-1,1):
            v = sign*(radius-1)/slope
            pgen = (v.denominator,v.numerator)
            p = rb.norm(pgen)
            if p==2 or not isprime(p):
                stats['nonprime norm'] += 1
                continue
            block = parts(rb.sq(pgen))
            coeff = tuple(block[i] for i in idx)
            directions = rb.rational_directions(*form(coeff,mask,signs))
            assert directions is not None
            print('QUOTIENT LIFT',t,'P',pgen,'p',p,'directions',directions,flush=True)
            for direction in directions:
                for z,q,w,r in completions(coeff,mask,signs,direction,stats):
                    grid, roots = reconstruct(coeff,mask,signs,z,w,p**4*q*r)
                    print('QUOTIENT COMPLETION',t,pgen,'norms',p,q,r,'grid',grid,'roots',roots,flush=True)
                    if min(grid)>0 and len(set(grid))==9:
                        print('FULL',flush=True)
                        raise SystemExit(90)


def search_height(limit):
    layout,coeff = quotient()
    moduli = (64, 81, 5, 7, 11, 13, 17, 19, 23)
    tables = [(mod,table(coeff,mod)) for mod in moduli]
    stats = Counter()
    for den in range(1,limit//2+1):
        for num in range(2*den,limit+1):
            if gcd(den,num)!=1:
                continue
            stats['coprime fractions'] += 1
            if not all(rows[den%mod][num%mod] for mod,rows in tables):
                continue
            stats['residue survivors'] += 1
            n = homogeneous(coeff,den,num)*den
            if n < 0 or isqrt(n)**2 != n:
                continue
            t = Fraction(num,den)
            stats['rational quotient points up to sign'] += 1
            print('QUOTIENT POINT',t,Fraction(isqrt(n),den**4),flush=True)
            lift(layout,t,stats)
    print('QUOTIENT RANGE',limit,dict(stats),flush=True)


if __name__ == '__main__':
    from sys import argv
    search_height(int(argv[1]))

