"""Two-free-block recovery on a cubed-centre interior edge."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt

from sympy import isprime

import WitnessResidualFourBlock as rb
from WitnessCubedTwoFree import cubed_parts, form, power, reconstruct, words
from WitnessFourPrimeOddInterior import rank_det, switched
from WitnessQuarticOddInteriorSearch import completions

ORDER = (0,1,2,3)
P = (8,7)
ROWS = ((0,0,0,5),(1,1,-1,-1),(1,-1,-1,1),(1,1,1,1))
SIGNS = (1,1,1,1)


def coefficients(P,Q,rows):
    indices, qmask, _, _ = rows
    parts = cubed_parts(P)
    X = rb.fourth(Q)
    return tuple(rb.mul(parts[j],X if q==1 else rb.star(X)) for j,q in zip(indices,qmask))


def recover(P,Q,rows,signs,stats):
    p,q = rb.norm(P),rb.norm(Q)
    coeff = coefficients(P,Q,rows)
    mask = rows[2]
    quad = form(coeff,mask,signs)
    dirs = rb.rational_directions(*quad)
    if dirs is None:
        stats['identity in first orientation'] += 1
        coeff,mask,signs = switched(coeff,mask,signs)
        quad = form(coeff,mask,signs)
        dirs = rb.rational_directions(*quad)
    assert dirs is not None, (P,Q,rows,signs)
    if dirs:
        stats['rational fibres'] += 1
        stats['rational directions'] += len(dirs)
        if stats['rational fibres']<=8:
            print('DIRECTIONS',P,Q,quad,dirs,flush=True)
    for direction in dirs:
        for z,r,w,s in completions(coeff,mask,signs,direction,stats):
            grid,roots = reconstruct(coeff,mask,signs,z,w,p**3*q*r*s)
            print('GRID',(p,q,r,s),Q,z,w,grid,roots,flush=True)
            if min(grid)>0 and len(set(grid))==9:
                print('FULL',P,Q,rows,signs,grid,flush=True)
                raise SystemExit(90)
            stats['degenerate grids'] += 1
            yield z,w,grid,roots


def control():
    rows = ((5,6,0,0),(1,1,1,-1),(1,1,-1,-1),(1,1,1,1))
    signs = (1,1,-1,-1)
    assert rank_det(rows)
    A = (2,1)
    B = rb.star(A)
    C = rb.sq(B)
    stats = Counter()
    got = list(recover(A,B,rows,signs,stats))
    assert any(z==rb.fourth(C) and w==rb.fourth(A)
               and min(grid)>0 and len(set(grid))==3 for z,w,grid,_ in got)
    print('CONTROL','raw rows',rows,'signs',signs,
          'determinant',rank_det(rows),'stats',dict(stats),flush=True)


def hensel(p, root, value, derivative, exponent):
    m = p
    for _ in range(1,exponent):
        delta = (-value(root)//m)*pow(derivative(root),-1,p) % p
        root += delta*m
        m *= p
        assert value(root)%m==0
    return root


def p113_parameters():
    p = rb.norm(P)
    assert p==113 and isprime(p)
    j = -P[0]*pow(P[1],-1,p)%p
    i = hensel(p,j,lambda t:t*t+1,lambda t:2*t,3)
    roots = [hensel(p,t,lambda u:2*u**4-1,lambda u:8*u**3,2)
             for t in range(1,p) if (2*t**4-1)%p==0]
    slopes = sorted({(t-1)*pow(i*(t+1),-1,p*p)%(p*p) for t in roots})
    assert len(slopes)==4
    print('LOCAL p',p,'i mod p^3',i,'lambda roots mod p^2',roots,
          'slopes mod p^2',slopes,flush=True)
    return p,i,slopes


def local_fourth_lead(Q,p,i):
    m = p**3
    x,y = Q
    if (x-i*y)%p==0:
        return None
    U = pow((x+i*y)*pow(x-i*y,-1,m),4,m)
    lead,rem = divmod(2*U-1,p*p)
    return lead%p if rem==0 else None


def rational_sqrt(value):
    if value<0:
        return None
    a,b = isqrt(value.numerator),isqrt(value.denominator)
    return Fraction(a,b) if a*a==value.numerator and b*b==value.denominator else None


def normal_associate(z):
    x,y = z
    return next((a,b) for a,b in ((x,y),(-x,-y),(-y,x),(y,-x)) if a>abs(b))


def conic(height, p, i):
    Kx,Ky = power(P,10)
    norm = p**5
    c,s = Fraction(Kx,norm),Fraction(Ky,norm)
    assert c*c+s*s==1
    A,B,C = 4*(1+c*c),-12*c,1+4*c*c
    T0,Y0 = c,2*c*c-1
    assert A*T0*T0+B*T0+C==Y0*Y0
    print('CONIC','c',c,'sin',s,'coefficients',(A,B,C),'anchor',(T0,Y0),flush=True)
    stats = Counter()
    directions = set()
    for den in range(1,height+1):
        for num in range(-height,height+1):
            if gcd(den,num)!=1:
                continue
            m = Fraction(num,den)
            if A==m*m:
                continue
            T = T0+(2*m*Y0-2*A*T0-B)/(A-m*m)
            assert (Y0+m*(T-T0))**2==A*T*T+B*T+C
            stats['secant slopes'] += 1
            z = rational_sqrt(1-T*T)
            if z is None:
                continue
            stats['circle lifts'] += 1
            for y in {z,-z}:
                u,v = c*T-s*y,s*T+c*y
                if u==-1:
                    continue
                t = v/(1+u)
                directions.add((t.denominator,t.numerator))
    for direction in sorted(directions):
        for z,q in rb.fourth_roots(direction,stats,'Q'):
            gens = {normal_associate(qgen) for zz in rb.gaussian_roots(z,q*q)
                    for qgen in rb.gaussian_roots(zz,q)}
            print('CONIC Q',direction,q,sorted(gens),flush=True)
            if q==p or not isprime(q):
                continue
            for Q in sorted(gens):
                lead = local_fourth_lead(Q,p,i)
                if lead is not None and pow(lead,(p-1)//4,p)==1:
                    list(recover(P,Q,ROWS,SIGNS,stats))
    print('CONIC RESULT','height',height,'directions',sorted(directions),dict(stats),flush=True)


def real_noncolliding(Q, P=P, rows=ROWS, signs=SIGNS):
    coeff = coefficients(P,Q,rows)
    mask = rows[2]
    a,b,c = form(coeff,mask,signs)
    delta = b*b-4*a*c
    if not c or delta <= 0 or isqrt(delta)**2 == delta:
        return False

    def tests(t):
        vs = tuple(rb.scale(z,s) for z,s in zip(words(coeff,mask,(1,t)),signs))
        f,_ = rb.signed_errors(vs,ORDER,(1,1,1,1))
        vs = tuple(rb.mul(rb.star(f),v) for v in vs)
        re,im = zip(*vs)
        return re+im+tuple(im[i]+sgn*im[j] for i,j in combinations(ORDER,2)
                           for sgn in (-1,1))

    for v0,vm,vp in zip(tests(0),tests(-1),tests(1)):
        k,l,m = 2*v0,vp-vm,vp+vm-2*v0
        if c*k==a*m and c*l==b*m:
            return False
    return True


def prime_fibres(p,slopes,height):
    for x in range(2,height+1):
        if x%p==0:
            continue
        residues = {x*t%(p*p) for t in slopes}
        for z in sorted(residues):
            first = (z+x-1)%(p*p)-x+1
            for y in range(first,x,p*p):
                if y==0 or gcd(x,y)!=1 or (x+y)%2==0:
                    continue
                q=x*x+y*y
                if q!=p and isprime(q):
                    yield (x,y),q


def congruence_fibres(p,i,slopes,height):
    stats = Counter()
    fixture = False
    for (x,y),q in prime_fibres(p,slopes,height):
        stats['prime norm satisfying p^2'] += 1
        lead = local_fourth_lead((x,y),p,i)
        assert lead is not None
        if pow(lead,(p-1)//4,p)!=1:
            continue
        stats['surviving p^3'] += 1
        if not fixture and real_noncolliding((x,y)):
            quad = form(coefficients(P,(x,y),ROWS),ROWS[2],SIGNS)
            delta = quad[1]**2-4*quad[0]*quad[2]
            mods = tuple(l for l in range(3,110,4)
                         if isprime(l) and pow(delta%l,(l-1)//2,l)==l-1)
            if mods:
                fixture = True
                print('CERTIFICATE', (x,y),q,'p^3 lead',lead,'quadratic',quad,
                      'moduli',mods,flush=True)
        list(recover(P,(x,y),ROWS,SIGNS,stats))
    print('CONGRUENCE RESULT','x range',(2,height),dict(stats),flush=True)
    assert fixture


def fourth_residues(m):
    if m%2==0:
        generators = ((1,y) for y in range(0,m,2))
    else:
        generators = ((x,y) for x,y in [(0,1),*((1,y) for y in range(m))]
                      if rb.norm((x,y))%m)
    residues = set()
    for z in generators:
        x,y = rb.fourth(z)
        residues.add((1,y*pow(x,-1,m)%m) if x%m else (0,1))
    return sorted(residues)


def modular_completion(Q, m, directions, P=P, rows=ROWS, signs=SIGNS):
    coeff = tuple((x%m,y%m) for x,y in coefficients(P,Q,rows))
    for z in directions:
        f,h = rb.signed_errors(words(coeff,rows[2],z),ORDER,signs)
        if rb.area(f,h)%m:
            continue
        for w in directions:
            if rb.mul(w,f)[1]%m==0 and rb.mul(w,h)[1]%m==0:
                return z,w
    return None


def local_fixture(p,i,slopes,height):
    moduli = (256,3,5,7,11,13,17,19,23,29,31)
    directions = {m:fourth_residues(m) for m in moduli}
    totals = Counter()
    for Q,q in prime_fibres(p,slopes,height):
        lead = local_fourth_lead(Q,p,i)
        if lead is None or pow(lead,(p-1)//4,p)!=1:
            continue
        totals['p^3 survivors tested'] += 1
        completions = {}
        for m in moduli:
            found = modular_completion(Q,m,directions[m])
            if found is None:
                totals[m] += 1
                break
            completions[m] = found
        else:
            if real_noncolliding(Q):
                print('LOCAL REAL',Q,q,'p^3 leading residue',lead,
                      'modular directions',completions,'counts',dict(totals),flush=True)
                return
    print('NO LOCAL REAL','height',height,dict(totals),flush=True)


if __name__ == '__main__':
    from sys import argv
    assert rank_det(ROWS)
    p,i,slopes = p113_parameters()
    if argv[1]=='local':
        local_fixture(p,i,slopes,int(argv[2]))
    else:
        control()
        conic(int(argv[1]),p,i)
        congruence_fibres(p,i,slopes,int(argv[2]))

