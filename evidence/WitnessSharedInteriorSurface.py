"""Symbolic common-interior determinant and rational component audits."""
from collections import Counter, defaultdict
from itertools import product
from fractions import Fraction
from math import gcd

from sympy import Poly, Symbol, ZZ
from sympy.polys.rings import ring

import WitnessResidualFourBlock as rb
from WitnessCubedTwoFree import SIGNS
from WitnessDoubleInteriorTwoFree import (MODULI, eliminant, layouts, normalized, parts, recover, square_lifts)

R,s,t = ring('s,t',ZZ)
LINEAR = tuple(normalized(f) for f in (t-s,t+s,s*t-1,s*t+1,(1-s)*t-(1+s),(1+s)*t-(s-1)))


def physical_orbit(ip,iq,signs):
    for perm,change in (((0,1,2,3),(1,1,1,1)),((1,0,2,3),(1,1,1,-1)),
                        ((0,1,3,2),(1,-1,1,1)),((1,0,3,2),(1,-1,-1,1))):
        sig = tuple(signs[j]*k for j,k in zip(perm,change))
        yield tuple(ip[j] for j in perm),tuple(iq[j] for j in perm),tuple(k*sig[0] for k in sig)


def symbolic():
    pp,qq = parts((R.one,s)),parts((R.one,t))
    words = {(i,j):rb.mul(pp[i],qq[j]) for i,j in product((0,3,4),repeat=2)}
    polys = defaultdict(Counter)
    examples = {}
    for kind,ip,iq in layouts():
        if kind!='same':
            continue
        mixed = ip.index(3)
        location = 'corner' if mixed<2 else 'edge'
        columns = tuple(words[i,j] for i,j in zip(ip,iq))
        for signs in SIGNS:
            f = normalized(eliminant(columns,signs))
            assert f
            polys[f][location] += 1
            examples.setdefault(f,[]).append((ip,iq,signs))
    for group in examples.values():
        assert len(group)==4 and set(group)==set(physical_orbit(*group[0]))
    return polys,examples


def factor():
    polys,examples = symbolic()
    supports = defaultdict(Counter)
    witness = {}
    profiles = Counter()
    for f,places in polys.items():
        c,factors = f.factor_list()
        check = R(c)
        profile = []
        for g,n in factors:
            check *= g**n
            g = normalized(g)
            supports[g].update(places)
            witness.setdefault(g,examples[f][0])
            bidegree = g.degree(s),g.degree(t)
            profile.append((bidegree,n))
        assert check==f
        profiles[tuple(sorted(profile))] += sum(places.values())
    print('FORMS',sum(sum(c.values()) for c in polys.values()),'UNIQUE',len(polys),flush=True)
    print('PROFILES',sorted(profiles.items()),flush=True)
    print('FACTORS',len(supports),'BIDEGREES',sorted(Counter((g.degree(s),g.degree(t)) for g in supports).items()),flush=True)
    print('LINEAR SUPPORT',[(str(g),dict(supports[g])) for g in LINEAR],flush=True)
    for g,c in sorted(supports.items(), key=lambda p:(p[0].degree(s),p[0].degree(t),str(p[0]))):
        print('FACTOR',g.degree(s),g.degree(t),dict(c),'example',witness[g],':',g,flush=True)


def components():
    polys,examples = symbolic()
    support = defaultdict(list)
    for f in polys:
        for g,_ in f.factor_list()[1]:
            g = normalized(g)
            if g not in LINEAR:
                support[g].extend(examples[f])
    return support


def switches(f):
    coeffs = f.as_expr_dict()
    d,e = f.degree(s),f.degree(t)
    yield normalized(R.from_dict({(j,i):c for (i,j),c in coeffs.items()}))
    yield normalized(R.from_dict({(i,j):(-1)**(i+j)*c for (i,j),c in coeffs.items()}))
    yield normalized(R.from_dict({(d-i,j):(-1)**i*c for (i,j),c in coeffs.items()}))
    yield normalized(R.from_dict({(i,e-j):(-1)**j*c for (i,j),c in coeffs.items()}))


def symmetries(support):
    unseen = set(support)
    orbits = []
    while unseen:
        f = min(unseen,key=str)
        todo = [f]
        orbit = {f}
        while todo:
            for g in switches(todo.pop()):
                if g not in orbit:
                    orbit.add(g)
                    todo.append(g)
        assert orbit<=unseen
        unseen.difference_update(orbit)
        orbits.append((f,len(orbit)))
    print('ORBITS',len(orbits),sorted(Counter((f.degree(s),f.degree(t),n) for f,n in orbits).items()),flush=True)
    return orbits


def local_points(m):
    ans = set()
    for x,y in [(1,y) for y in range(m)]+[(0,1)]:
        a,b = rb.sq((x,y))
        a,b = a%m,b%m
        ans.add((1,b*pow(a,-1,m)%m) if a else (0,1))
    return tuple(sorted(ans))


def odd_obstruction(f,m,points):
    d,e = f.degree(s),f.degree(t)
    coeff = [(i,j,c%m) for (i,j),c in f.as_expr_dict().items() if c%m]
    xs = [tuple(pow(a,d-i,m)*pow(b,i,m)%m for i in range(d+1)) for a,b in points]
    ys = [tuple(pow(a,e-j,m)*pow(b,j,m)%m for j in range(e+1)) for a,b in points]
    return not any(sum(c*x[i]*y[j] for i,j,c in coeff)%m==0 for x,y in product(xs,ys))


def dyadic_obstruction(f):
    chart = normalized(R.from_dict({(i,j):4**(i+j)*c for (i,j),c in f.as_expr_dict().items()}))
    points = [(0,0)]
    for k in range(1,6):
        m = 1<<k
        coeff = [(i,j,int(c)%m) for (i,j),c in chart.as_expr_dict().items() if int(c)%m]
        lifts = ((x+u*(m//2),y+v*(m//2)) for (x,y),(u,v) in product(points,product((0,1),repeat=2)))
        points = [(x,y) for x,y in lifts if sum(c*pow(x,i,m)*pow(y,j,m) for i,j,c in coeff)%m==0]
        if not points:
            return m
    return None


def local(support):
    places = (3,5,7,11,13,17,19,23,29,31,37,41,43)
    sets = {m:local_points(m) for m in places}
    counts = Counter()
    remaining = {}
    excluded_layouts = Counter()
    for f,metadata in support.items():
        k = dyadic_obstruction(f)
        if k:
            counts[('dyadic',k,f.degree(t))] += 1
            print('UNIVERSAL',k,'degree',f.degree(t),'representative',metadata[0],flush=True)
            excluded_layouts.update('corner' if ip.index(3)<2 else 'edge' for ip,_,_ in metadata)
            continue
        m = next((m for m in places if odd_obstruction(f,m,sets[m])),None)
        if m:
            counts[('odd',m,f.degree(t))] += 1
            excluded_layouts.update('corner' if ip.index(3)<2 else 'edge' for ip,_,_ in metadata)
            continue
        remaining[f] = metadata
    print('LOCAL',sorted(counts.items()),'SURVIVING',sorted(Counter(f.degree(t) for f in remaining).items()),flush=True)
    print('EXCLUDED LAYOUTS',dict(sorted(excluded_layouts.items())),flush=True)
    return remaining


T,x = ring('x',ZZ)


def qroots(f, cache):
    assert f
    f = normalized(f)
    if f not in cache:
        if any(f.LC%m and all(f.evaluate(x,i)%m for i in range(m)) for m in MODULI):
            cache[f] = ()
        else:
            roots = Poly.from_dict(f.as_expr_dict(),Symbol('x'),domain=ZZ).ground_roots()
            cache[f] = tuple(sorted(Fraction(int(r.p),int(r.q)) for r in roots))
    return cache[f]


def fiber(f, a):
    d = f.degree(s)
    v = {}
    for (i,j),c in f.as_expr_dict().items():
        v[j,] = v.get((j,),0)+c*a.numerator**i*a.denominator**(d-i)
    return T.from_dict(v)


def section(f, k, shift):
    den = k.denominator*shift.denominator
    lm = int(den*k)*x+int(den*shift)
    d = f.degree(t)
    powers = (T(den**d),*(lm**j*den**(d-j) for j in range(1,d+1)))
    return sum(c*x**i*powers[j] for (i,j),c in f.as_expr_dict().items())


FIBERS = tuple(map(Fraction,('0','1','1/2','2','1/3','3','2/3','3/2','3/4','4/3','4/5','5/4',
                            '8/15','15/8','5/12','12/5','12/35','35/12')))
SECTIONS = tuple((Fraction(k),Fraction(h)) for k,h in
    product((1,-1,2,-2),('0','4/3','-4/3','4/5','-4/5'))) + ((Fraction(1,2),Fraction(0)),(Fraction(-1,2),Fraction(0)))


def rational_points(support, mode):
    fibers = FIBERS if mode=='fibers' else ()
    if mode=='squarefibers':
        former_norms = (313,433,593,36000361)
        fibers = tuple(sorted({Fraction(2*a*b,a*a-b*b) for a in range(2,17) for b in range(1,a)
                              if gcd(a,b)==1 and (a+b)%2 and a*a+b*b not in former_norms}))
    cache = {}
    points = defaultdict(set)
    slopes = Counter()
    for f,metadata in support.items():
        if fibers:
            for a in fibers:
                g = fiber(f,a)
                assert g
                pts = [(a,b) for b in qroots(g,cache)]
                if g.degree()<f.degree(t):
                    pts.append((a,None))
                for pt in pts:
                    points[pt].update(metadata)
        else:
            if mode=='tangents':
                if f.get((0,0),0) or not f.get((0,1),0):
                    continue
                k = Fraction(-int(f.get((1,0),0)),int(f[0,1]))
                slopes[k] += 1
                lines = ((k,Fraction(0)),)
            else:
                lines = SECTIONS
            for k,shift in lines:
                for a in qroots(section(f,k,shift),cache):
                    points[a,k*a+shift].update(metadata)
    print('POINT SEARCH',mode,'components',len(support),'unique univariate forms',len(cache),
          'charts',fibers if fibers else sorted(slopes.items()) if mode=='tangents' else SECTIONS,
          'rational pairs',len(points),flush=True)
    stats = Counter()
    retained = set()
    for (a,b),metadata in sorted(points.items(),key=str):
        if b is None:
            stats['infinite t'] += 1
            continue
        coord_match = b in (a,-a) or a*b in (1,-1) or (1-a)*b==1+a or (1+a)*b==a-1
        stats['on six lines' if coord_match else 'off six lines'] += 1
        if not coord_match and a and b and abs(a)!=1 and abs(b)!=1:
            retained.add((a,b))
        pp = square_lifts((a.denominator,a.numerator))
        qq = square_lifts((b.denominator,b.numerator))
        if not pp or not qq:
            continue
        stats['both square lifts'] += 1
        pgen,p = pp[0]
        qgen,q = qq[0]
        print('BOTH SQUARE LIFTS',a,b,pgen,qgen,p,q,len(metadata),flush=True)
        if p==q or rb.factors(p)!=(p,) or rb.factors(q)!=(q,):
            stats['repeated or composite norm'] += 1
            continue
        stats['fresh prime pair'] += 1
        for ip,iq,signs in sorted(metadata):
            recover(pgen,p,ip,iq,signs,(b.denominator,b.numerator),stats,set())
    print('PAIRS',sorted(points,key=str),flush=True)
    print('NON-AXIAL OFF-LINE PAIRS',sorted(retained),flush=True)
    print('POINT COUNTS',mode,dict(sorted(stats.items())),flush=True)


GRAPHS = ((1,0,0,1),(-1,0,0,1),(0,1,1,0),(0,-1,1,0),(1,1,-1,1),(1,-1,1,1))


def exceptional(support):
    cache = {}
    crossings = defaultdict(set)
    drops = defaultdict(set)
    for f in support:
        d,e = f.degree(s),f.degree(t)
        cf = f.as_expr_dict()
        top = T.from_dict({(i,):c for (i,j),c in cf.items() if j==e})
        for a in qroots(top,cache):
            drops[a].add((d,e))
        for k,l,m,n in GRAPHS:
            num,den = k*x+l,m*x+n
            powers = tuple(num**j*den**(e-j) for j in range(e+1))
            g = sum(c*x**i*powers[j] for (i,j),c in cf.items())
            for a in qroots(g,cache):
                y,z = k*a+l,m*a+n
                assert y or z
                crossings[a,y/z if z else None].add((d,e))
    print('FINITE DEGREE-DROP FIBERS',sorted(drops.items()),flush=True)
    print('RATIONAL LINEAR-RESIDUAL CROSSINGS',sorted(crossings.items(),key=str),flush=True)
    for f in support:
        g = fiber(f,Fraction(0))
        if Fraction(1) in qroots(g,cache):
            print('EXCEPTIONAL EXAMPLE',support[f][0],'factor degree',f.degree(t),
                  'fiber at s=0',normalized(g),flush=True)
            break


if __name__ == '__main__':
    import sys
    if len(sys.argv)==1:
        factor()
    else:
        support = components()
        if sys.argv[1]=='exceptional':
            exceptional(support)
        elif sys.argv[1]=='local':
            symmetries(support)
            local(support)
        else:
            rational_points(support,sys.argv[1])
