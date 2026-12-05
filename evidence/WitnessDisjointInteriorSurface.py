"""Symbolic disjoint-interior placement and the Gaussian square cover."""
from collections import Counter, defaultdict
from itertools import product
from fractions import Fraction
from math import gcd
from subprocess import TimeoutExpired, run as run_process

from sympy import GF, ZZ
from sympy.polys.domains import QQ_I
from sympy.polys.rings import ring

import WitnessResidualFourBlock as rb
from WitnessCubedTwoFree import SIGNS
from WitnessDoubleInteriorTwoFree import eliminant, layouts, normalized, parts, recover, square_lifts
from WitnessSharedInteriorSurface import R,s,t,physical_orbit,switches,dyadic_obstruction,odd_obstruction,local_points


def symbolic():
    pp,qq = parts((R.one,s)),parts((R.one,t))
    words = {(i,j):rb.mul(pp[i],qq[j]) for i,j in product((0,3,4),repeat=2)}
    polys = defaultdict(set)
    for kind,ip,iq in layouts():
        if kind!='different':
            continue
        cols = tuple(words[i,j] for i,j in zip(ip,iq))
        for signs in SIGNS:
            f = normalized(eliminant(cols,signs))
            assert f
            polys[f].add((ip,iq,signs))
    for records in polys.values():
        unseen = set(records)
        while unseen:
            orbit = set(physical_orbit(*next(iter(unseen))))
            assert orbit<=unseen and len(orbit)==4
            unseen.difference_update(orbit)
    return polys


def bidegree(f):
    return f.degree(s),f.degree(t)


def irreducibles(polys):
    support = defaultdict(set)
    profiles = Counter()
    for f,metadata in polys.items():
        c,factors = f.factor_list()
        check = R(c)
        for g,n in factors:
            check *= g**n
            support[normalized(g)].update(metadata)
        assert check==f
        profiles[tuple(sorted((bidegree(g),n) for g,n in factors))] += len(metadata)
    print('FORMS',sum(map(len,polys.values())),'UNIQUE',len(polys),'multiplicities',
          sorted(Counter(map(len,polys.values())).items()),flush=True)
    print('PROFILES',sorted(profiles.items()),flush=True)
    print('FACTORS',len(support),'BIDEGREES',sorted(Counter(map(bidegree,support)).items()),flush=True)
    for f,metadata in sorted(support.items(),key=lambda z:(bidegree(z[0]),str(z[0]))):
        if min(bidegree(f))<2:
            print('LOW',bidegree(f),len(metadata),f,flush=True)
    return support


def orbit_reps(support):
    unseen = set(support)
    reps = []
    while unseen:
        f = min(unseen,key=lambda g:(bidegree(g),str(g)))
        orbit = {f}
        todo = [f]
        while todo:
            for g in switches(todo.pop()):
                if g not in orbit:
                    orbit.add(g)
                    todo.append(g)
        assert orbit<=unseen
        unseen.difference_update(orbit)
        reps.append((f,orbit))
    return reps


def analyze():
    polys = symbolic()
    support = irreducibles(polys)
    reps = orbit_reps({f: v for f,v in support.items() if min(bidegree(f))>0})
    print('ORBITS',len(reps),sorted(Counter((bidegree(f),len(o)) for f,o in reps).items()),flush=True)
    moduli = (3,5,7,11,13,17,19)
    pointsets = {m:local_points(m) for m in moduli}
    remaining = {}
    counts = Counter()
    for f,metadata in support.items():
        if min(bidegree(f))==0:
            counts[('axis',bidegree(f))] += 1
            continue
        m = dyadic_obstruction(f)
        if m:
            counts[('dyadic',m,bidegree(f))] += 1
            continue
        m = next((m for m in moduli if odd_obstruction(f,m,pointsets[m])),None)
        if m:
            counts[('odd',m,bidegree(f))] += 1
            continue
        remaining[f] = metadata
    print('LOCAL',sorted(counts.items()),'SURVIVING',sorted(Counter(map(bidegree,remaining)).items()),flush=True)
    return reps,remaining


def chosen(reps,remaining):
    for idx,(f,orbit) in enumerate(reps):
        eligible = orbit&remaining.keys()
        if eligible:
            shape = min(map(bidegree,eligible))
            g = min((h for h in eligible if bidegree(h)==shape),key=str)
            yield idx,g,len(orbit),len(eligible)


T,v = ring('v',ZZ)


def coefficients(f, lift_t=False):
    assert f.degree(s)==2
    d = f.degree(t)
    powers = tuple((2*v)**j*(1-v*v)**(d-j) if lift_t else v**j for j in range(d+1))
    coeff = [T.zero,T.zero,T.zero]
    for (i,j),c in f.as_expr_dict().items():
        coeff[i] += c*powers[j]
    return coeff


def discriminant(f, lift_t=False):
    C,B,A = coefficients(f,lift_t)
    delta = B*B-4*A*C
    content,factors = delta.factor_list()
    odd_degrees = [(g.degree(),k) for g,k in factors if k%2]
    degree = sum(n for n,_ in odd_degrees)
    assert degree
    return (degree-1)//2,degree,content,factors


K,z = ring('z',QQ_I)


def multiplicity(f,g):
    if not f:
        return float('inf')
    m = 0
    while True:
        q,r = divmod(f,g)
        if r:
            return m
        f,m = q,m+1


def square_branches(f):
    coeff = [K.from_dict(g.as_expr_dict()) for g in coefficients(f,True)]
    content = coeff[0].gcd(coeff[1]).gcd(coeff[2])
    C,B,A = [g.exquo(content) for g in coeff]
    size = max(g.degree() for g in (A,B,C))
    infinity = tuple(K.from_dict({(size-i,):c for (i,),c in g.items()}) for g in (A,B,C))
    branch = 0
    for finite,(AA,BB,CC) in ((True,(A,B,C)),(False,infinity)):
        disc = BB*BB-4*AA*CC
        for tau in (QQ_I(0,1),QQ_I(0,-1)):
            h = AA*tau*tau+BB*tau+CC
            hderiv = 2*AA*tau+BB
            factors = h.factor_list()[1] if finite else [(z,multiplicity(h,z))]
            for g,m in factors:
                if not m:
                    continue
                if multiplicity(AA,g):
                    assert not multiplicity(hderiv,g)
                    branch += g.degree()*(m%2)
                else:
                    ell = multiplicity(hderiv,g)
                    d = multiplicity(disc,g)
                    if d%2:
                        branch += g.degree()*(min(2*ell,d)%2)
                    else:
                        low = min(ell,d//2)
                        assert low<=m
                        branch += g.degree()*((low%2)+((m-low)%2))
    return branch


def square_lift(f):
    d,e = bidegree(f)
    sm = tuple((2*s)**i*(1-s*s)**(d-i) for i in range(d+1))
    tm = tuple((2*t)**j*(1-t*t)**(e-j) for j in range(e+1))
    return normalized(sum(c*sm[i]*tm[j] for (i,j),c in f.as_expr_dict().items()))


def singular_genus(f, timeout):
    script = ('LIB "normal.lib"; ring r=0,(s,t),dp; poly f='+str(f).replace('**','^')
              +'; ideal J=f; int g=genus(J); print("GENUS_RESULT "+string(g)); quit;')
    try:
        result = run_process(['Singular','-q'],input=script,capture_output=True,text=True,timeout=timeout)
    except TimeoutExpired:
        return 'timeout'
    out = result.stdout.splitlines()
    reported = [line for line in out if line.startswith('GENUS_RESULT ')]
    if len(reported)!=1 or any(line.lstrip().startswith('?') for line in out):
        raise RuntimeError(result.stdout+result.stderr)
    return int(reported[0].split()[-1])


def one_square_branch(f, coordinate):
    ii = QQ_I(0,1)
    coefficients = {}
    for (a,b),c in f.as_expr_dict().items():
        i,j = (a,b) if coordinate==0 else (b,a)
        coefficients[j,] = coefficients.get((j,),QQ_I.zero)+QQ_I.convert(c)*ii**i
    h = K.from_dict(coefficients)
    return any(m==1 and g.degree()>0 and g.monic() not in (z-ii,z+ii)
               for g,m in h.factor_list()[1])


def torus_polynomial(layout):
    ip,iq,sg = layout
    alpha,beta = (-1,-1,1,0),(-1,1,0,1)
    coef = Counter()
    for i,j in product(range(4),repeat=2):
        if j<=i:
            continue
        a,b = ip[j]-ip[i],iq[j]-iq[i]
        c = (alpha[i]*beta[j]-alpha[j]*beta[i])*sg[i]*sg[j]
        coef[a,b] += c
        coef[-a,-b] -= c
    coef = {ij:c for ij,c in coef.items() if c}
    a,b = min(i for i,j in coef),min(j for i,j in coef)
    h = R.from_dict({(i-a,j-b):c for (i,j),c in coef.items()})
    for f in (s-1,s+1,t-1,t+1):
        while True:
            q,r = divmod(h,f)
            if r:
                break
            h = q
    return normalized(h)


def width_two(f):
    choices = [(a,b) for a,b in product(range(-4,5),repeat=2) if a>0 or (a==0 and b>0)]
    for a,b in sorted(choices,key=lambda p:(abs(p[0])+abs(p[1]),p)):
        if gcd(a,b)!=1:
            continue
        values = [a*i+b*j for i,j in f]
        if max(values)-min(values)>2:
            continue
        c,d = next((c,d) for c,d in product(range(-4,5),repeat=2) if a*d-b*c==1)
        cf = {(a*i+b*j,c*i+d*j):v for (i,j),v in f.items()}
        xlo,ylo = min(i for i,j in cf),min(j for i,j in cf)
        return (a,b,c,d),normalized(R.from_dict({(i-xlo,j-ylo):v for (i,j),v in cf.items()}))
    return None


def torus_genera(f):
    coeff = [K.zero,K.zero,K.zero]
    for (i,j),c in f.items():
        coeff[i] += c*z**j
    assert coeff[0] and coeff[2]
    C,B,A = coeff
    delta = B*B-4*A*C
    deg = sum(g.degree() for g,m in delta.factor_list()[1] if m%2)
    Cd,Bd,Ad = [K.from_dict({(2*i,):c for (i,),c in g.items()}) for g in coeff]
    content = Ad.gcd(Bd).gcd(Cd)
    A,B,C = (g.exquo(content) for g in (Ad,Bd,Cd))
    delta = B*B-4*A*C
    dg = sum(g.degree() for g,m in delta.factor_list()[1] if m%2)
    if not deg or not dg:
        return ('split',deg,dg)
    d = max(g.degree() for g in (A,B,C))
    reverse = tuple(K.from_dict({(d-i,):c for (i,),c in g.items()}) for g in (A,B,C))
    branches = 0
    for finite,(AA,BB,CC) in ((True,(A,B,C)),(False,reverse)):
        for xzero, middle, xinf in ((CC,BB,AA),(AA,BB,CC)):
            disc = middle*middle-4*xzero*xinf
            roots = xzero.factor_list()[1] if finite else [(z,multiplicity(xzero,z))]
            for g,m in roots:
                if not m:
                    continue
                ell = multiplicity(middle,g)
                if multiplicity(xinf,g):
                    assert not ell
                    branches += g.degree()*(m%2)
                    continue
                r = multiplicity(disc,g)
                if r%2:
                    branches += g.degree()*(min(2*ell,r)%2)
                else:
                    low = min(ell,r//2)
                    branches += g.degree()*((low%2)+((m-low)%2))
    base,one = (deg-1)//2,(dg-1)//2
    assert branches and branches%2==0
    return base,one,branches,2*one-1+branches//2


def torus_audit(cases, remaining):
    values = Counter()
    for idx,f,_,_ in cases:
        layout = min(remaining[f])
        w = width_two(torus_polynomial(layout))
        if not w:
            continue
        change,g = w
        result = torus_genera(g)
        values[result] += 1
        print('TORIC',idx,bidegree(f),change,result,g,flush=True)
    print('TORIC TOTAL',sorted(values.items()),flush=True)


def toric_branch(f, coordinate):
    indices = [ij[coordinate] for ij in f]
    for bound in (min(indices),max(indices)):
        coeff = {(ij[1-coordinate],):c for ij,c in f.items() if ij[coordinate]==bound}
        h = T.from_dict(coeff)
        if any(m==1 and g.degree()>0 and g.get((0,),0) for g,m in h.factor_list()[1]):
            return True
    return False


def smooth_rational_point(f):
    fs = f.diff(s)
    ft = f.diff(t)
    def value(g,a,b):
        return sum(c*a**i*b**j for (i,j),c in g.items())
    return next(((a,b) for a,b in product((1,-1,0),repeat=2)
                 if not value(f,a,b) and (value(fs,a,b) or value(ft,a,b))),None)


def toric_bound(cases, remaining, start, stop):
    for idx,f,_,_ in cases:
        if not start<=idx<stop:
            continue
        g = torus_polynomial(min(remaining[f]))
        point = smooth_rational_point(g)
        if not point or len(g.factor_list()[1])!=1:
            print('BOUND',idx,'absolute irreducibility unchecked',flush=True)
            continue
        base = singular_genus(g,0.5)
        a,b = (toric_branch(g,i) for i in (0,1))
        degree = 4 if a and b else 2 if a or b else 1
        lower = (degree*(base-1)+1) if isinstance(base,int) else None
        print('BOUND',idx,'base',base,'cover degree at least',degree,'genus at least',lower,flush=True)


def ramification_count(f, direction, prime):
    F,y,x = ring('y,x',GF(prime))
    if direction==0:
        g = F.from_dict({(j,i):c for (i,j),c in f.items()})
        degree = f.degree(t)
    elif direction==1:
        g = F.from_dict(f.as_expr_dict())
        degree = f.degree(s)
    else:
        degree = f.total_degree()
        g = sum(c*(x-y)**i*y**j for (i,j),c in f.items())
    if g.degree(y)!=degree:
        return 0,degree
    delta = g.discriminant()
    if not delta:
        return 0,degree
    var = delta.ring.gens[0]
    bad = delta.gcd(delta.diff(var))
    thin = delta.exquo(bad)
    simple = thin.exquo(thin.gcd(bad))
    lc = delta.ring.from_dict({(j,):v for (i,j),v in g.items() if i==degree})
    return simple.exquo(simple.gcd(lc)).degree(),degree


def ramification_audit(cases, remaining):
    from pathlib import Path
    targets = {int(line.split()[1]) for name in ('Bound0','Bound1')
               for line in Path(f'WitnessDisjointInteriorSurface{name}.log').read_text().splitlines()
               if line.startswith('BOUND ') and 'base timeout' in line}
    counts = Counter()
    for idx,f,_,_ in cases:
        g = torus_polynomial(min(remaining[f]))
        if idx not in targets or width_two(g):
            continue
        point = smooth_rational_point(g)
        local_factors = g.factor_list()[1]
        assert point and len(local_factors)==1 and local_factors[0][1]==1
        branches = all(toric_branch(g,i) for i in (0,1))
        result = None
        for direction,prime in product((0,1,2),(101,103)):
            simple,d = ramification_count(g,direction,prime)
            base = (simple+1)//2-d+1
            lower = 4*base-3 if branches and base>0 else base
            if result is None or lower>result[0]:
                result = lower,base,simple,d,direction,prime
            if lower>=29:
                break
        print('RAMIFICATION',idx,result,'independent square branches',branches,flush=True)
        counts['at least 29' if result[0]>=29 else 'unresolved'] += 1
    print('RAMIFICATION TOTAL',dict(counts),flush=True)


def genus_audit(cases, mode, start, stop):
    for idx,g,_,_ in cases:
        if not start<=idx<stop:
            continue
        if mode=='base':
            value = singular_genus(g,1.1)
            u,v = (one_square_branch(g,i) for i in (0,1))
            print('BASE GENUS',idx,bidegree(g),value,'simple separate square branches',u,v,flush=True)
            continue
        if min(bidegree(g))!=2:
            continue
        if g.degree(s)!=2:
            g = R.from_dict({(j,i):c for (i,j),c in g.as_expr_dict().items()})
        a,d,_,_ = discriminant(g)
        b,e,_,_ = discriminant(g,True)
        if mode=='quadratic':
            print('QUADRATIC',idx,bidegree(g),'base',a,d,'one square',b,e,flush=True)
        elif mode=='branches':
            branch = square_branches(g)
            assert branch>0 and branch%2==0
            print('BRANCHES',idx,'base',a,'one square',b,'branch count',branch,'two squares',2*b-1+branch//2,flush=True)
        else:
            lift = square_lift(g)
            fs = lift.factor_list()[1]
            print('FULL SQUARE',idx,bidegree(lift),'factors',[(bidegree(f),n) for f,n in fs],
                  'genera',[singular_genus(f,5) for f,n in fs],flush=True)


OLD_NORMS = (313,433,593,36000361)


def homogeneous(f,a,b,d,mod=None):
    if mod:
        return sum((c%mod)*pow(b,i,mod)*pow(a,d-i,mod) for (i,),c in f.items())%mod
    return sum(c*b**i*a**(d-i) for (i,),c in f.items())


def find_points(idx,f,metadata,limit):
    assert f.degree(s)==2
    C,B,A = coefficients(f,True)
    delta = B*B-4*A*C
    d = 2*f.degree(t)
    mods = (3,5,7,11,13,17,19,23,29,31,37,41,43)
    tests = []
    for m in mods:
        sq = {j*j%m for j in range(m)}
        tests.append((m,[tuple(homogeneous(delta,a,b,2*d,m) in sq for b in range(m)) for a in range(m)]))
    stats = Counter()
    print('SEARCH',idx,'height',limit,'layouts',len(metadata),'representative',min(metadata),'factor',f,flush=True)
    for a in range(2,limit+1):
        rows = [(m,table[a%m]) for m,table in tests]
        for b in range(1-a,a,1):
            if not b or (a+b)%2==0 or gcd(a,b)!=1:
                continue
            q = a*a+b*b
            if q in OLD_NORMS:
                continue
            stats['primitive Q slopes'] += 1
            if any(not row[b%m] for m,row in rows):
                continue
            stats['survive discriminant residues'] += 1
            D = homogeneous(delta,a,b,2*d)
            y = rb.integer_root(D)
            if y is None:
                continue
            stats['square discriminants'] += 1
            ac,bc,cc = (homogeneous(g,a,b,d) for g in (A,B,C))
            assert y*y==bc*bc-4*ac*cc
            if ac:
                sroots = {Fraction(-bc+y,2*ac),Fraction(-bc-y,2*ac)}
            elif bc:
                sroots = {Fraction(-cc,bc)}
            else:
                if not cc:
                    raise AssertionError(('zero fiber',a,b))
                sroots = set()
            for u in sorted(sroots):
                v0 = Fraction(2*a*b,a*a-b*b)
                stats['finite rational determinant points'] += 1
                print('POINT',u,v0,'Q',(a,b),'norm',q,flush=True)
                for pgen,p in square_lifts((u.denominator,u.numerator)):
                    stats['both Gaussian square lifts'] += 1
                    if p in OLD_NORMS or p==q or rb.factors(p)!=(p,) or rb.factors(q)!=(q,):
                        stats['excluded norm pair'] += 1
                        continue
                    stats['fresh prime pair'] += 1
                    print('FRESH PRIME PAIR',pgen,(a,b),p,q,flush=True)
                    for ip,iq,signs in sorted(metadata):
                        recover(pgen,p,ip,iq,signs,(v0.denominator,v0.numerator),stats,set())
    print('SEARCH COUNTS',idx,dict(sorted(stats.items())),flush=True)


if __name__=='__main__':
    import sys
    reps,remaining = analyze()
    cases = tuple(chosen(reps,remaining))
    if len(sys.argv)==1:
        for idx,g,n,m in cases:
            print('ORBIT',idx,bidegree(g),n,m,'example',min(remaining[g]),':',g,flush=True)
    elif sys.argv[1]=='torus':
        torus_audit(cases,remaining)
    elif sys.argv[1]=='bound':
        toric_bound(cases,remaining,int(sys.argv[2]),int(sys.argv[3]))
    elif sys.argv[1]=='ramification':
        ramification_audit(cases,remaining)
    elif sys.argv[1]=='points':
        idx = int(sys.argv[2])
        f = next(g for i,g,_,_ in cases if i==idx)
        find_points(idx,f,remaining[f],int(sys.argv[3]))
    else:
        genus_audit(cases,sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
