"""Use rational points on the selected discriminant section to recover Q^4."""
from ast import literal_eval
from collections import Counter
from fractions import Fraction
from math import gcd, isqrt

from sympy import isprime

from WitnessFourPrimeOddInterior import census, fibre, rb, real_noncolliding, recover, u
from WitnessQuarticOddInteriorSearch import coefficients, homogeneous


def rational_square(poly, t):
    degree = len(poly)-1
    den = t.denominator
    x = homogeneous(poly,den,t.numerator) * den**(degree%2)
    if x < 0:
        return None
    y = isqrt(x)
    return Fraction(y,den**((degree+1)//2)) if y*y==x else None


def anchors(poly, height):
    pts = []
    for den in range(1,height+1):
        for num in range(-height,height+1):
            if gcd(den,num)!=1:
                continue
            t = Fraction(num,den)
            y = rational_square(poly,t)
            if y is not None:
                pts.append((t,y))
    return pts


def conic(poly, anchor, height):
    t0,y0 = anchor
    a,b = (poly+(0,)*(3-len(poly)))[2],(poly+(0,)*(3-len(poly)))[1]
    for den in range(1,height+1):
        for num in range(-height,height+1):
            if gcd(num,den)!=1:
                continue
            m = Fraction(num,den)
            if a==m*m:
                continue
            t = t0+(2*m*y0-2*a*t0-b)/(a-m*m)
            y = y0+m*(t-t0)
            assert rational_square(poly,t)==abs(y)
            yield t


def quartic_tangent(poly, pt):
    t,y = pt
    if y==0:
        return None
    ys = sum(i*c*t**(i-1) for i,c in enumerate(poly) if i>=1)/(2*y)
    ys2 = (sum((i*(i-1)//2)*c*t**(i-2) for i,c in enumerate(poly) if i>=2)-ys**2)/(2*y)
    v3 = 2*ys*ys2-sum((i*(i-1)*(i-2)//6)*c*t**(i-3)
                       for i,c in enumerate(poly) if i>=3)
    v4 = ys2*ys2-(poly[4] if len(poly)==5 else 0)
    if v4==0:
        return None
    t2 = t-v3/v4
    y2 = y+ys*(t2-t)+ys2*(t2-t)**2
    assert rational_square(poly,t2)==abs(y2)
    return t2,y2


def even_quotient(poly, height):
    points = set()
    for flip in (False,True):
        chart = poly[::2]
        if flip:
            chart = chart[::-1]
        seeds = anchors(chart,32)
        values = {t for t,_ in seeds}
        if seeds:
            anchor = min(seeds,key=lambda pt:(max(abs(pt[0].numerator),pt[0].denominator),pt[0]))
            values.update(conic(chart,anchor,height))
        print('QUOTIENT CONIC',('reciprocal' if flip else 'direct'),'coefficients',chart,
              'anchors',len(seeds),'directions',len(values),flush=True)
        for t in values:
            if t<0 or (flip and not t):
                continue
            a,b = isqrt(t.numerator),isqrt(t.denominator)
            if a*a==t.numerator and b*b==t.denominator:
                v = Fraction(b,a) if flip else Fraction(a,b)
                points.update((v,-v))
    return points


def guided(P,layout,lower,limit):
    p = rb.norm(P)
    pr,q,r,s = layout[0]
    assert p==53 and pr[0]==-2 and pr[1]==1 and pr[3]==-2
    assert q[0]!=q[3] and r[0]==r[3] and s[0]==s[3] and layout[1][0]==layout[1][2]==layout[1][3]
    modulus = p*p
    stats = Counter()
    for x in range(lower+1,limit+1):
        if x%modulus==0:
            candidates = range(1,x)
        else:
            candidates = sorted({y for a in {0,x%modulus,(-x)%modulus}
                                 for y in range(a,x,modulus) if y>0})
        for y in candidates:
            if (x+y)%2==0 or gcd(x,y)!=1:
                continue
            stats['primitive opposite-parity magnitudes'] += 1
            qnorm = x*x+y*y
            if not isprime(qnorm) or qnorm==p:
                continue
            assert 2*qnorm > p**4
            for sign in (-1,1):
                Q = (x,sign*y)
                stats['fixed fibres'] += 1
                if not stats['real noncolliding fixture'] and real_noncolliding(P,Q,layout):
                    stats['real noncolliding fixture'] += 1
                    print('GUIDED REAL',Q,qnorm,flush=True)
                list(recover(P,Q,layout,stats,'p^2 congruence'))
    print('GUIDED','modulus',modulus,'coordinate range',(lower+1,limit),dict(stats),flush=True)


def normal_associate(z):
    x,y = z
    return next((a,b) for a,b in ((x,y),(-x,-y),(-y,x),(y,-x)) if a>abs(b))


def lift_Q(P,layout,points,deep):
    p = rb.norm(P)
    stats = Counter()
    for t in sorted(points):
        stats['rational directions tested'] += 1
        direction = (t.denominator,t.numerator)
        for z,q in rb.fourth_roots(direction,stats,'Q'):
            stats['Gaussian fourth directions'] += 1
            if p==q or not isprime(q):
                stats['Q norm collision or composite'] += 1
                continue
            generators = {normal_associate(qgen) for zz in rb.gaussian_roots(z,q*q)
                          for qgen in rb.gaussian_roots(zz,q)}
            for Q in sorted(generators):
                print('GAUSSIAN LIFT',t,Q,q,'within earlier coordinate range',Q[0]<=deep,flush=True)
                if Q[0]<=deep:
                    stats['earlier coordinate range'] += 1
                    continue
                stats['new fixed fibres'] += 1
                list(recover(P,Q,layout,stats,'constructed section point'))
    return stats


def experiment(log,anchor_height,height,guided_limit):
    with open(log) as stream:
        section = next(line for line in stream if line.startswith('SECTION '))
    _,_,P,orbit,_,base,_ = literal_eval(section[8:].split(' layout ')[0])
    rows,signs = census()[orbit][0]
    assert signs==(1,-1,-1,-1)
    # The old sign pattern would require -1 to be a fourth power at 53.
    # With corner b zero, all three extreme projections must instead agree.
    layout = rows,(1,-1,1,1)
    genus,g,disc,core = fibre(P,layout)
    circle = u*u+1
    conic_core = core.exquo(circle) if not core.rem(circle) else core
    poly = coefficients(conic_core)
    print('MODEL',P,'neighbour of marked orbit',orbit,'unmarked',base,
          'layout',layout,'genera',genus,'search core',conic_core,
          'content',g,'discriminant',disc,flush=True)
    degree = len(poly)-1
    if degree==0:
        print('CONSTANT CURVE',poly,flush=True)
        return
    points = set()
    for flip in (False,True):
        even_poly = poly+(0,)*(degree%2)
        chart = even_poly[::-1] if flip else poly
        while len(chart)>1 and chart[-1]==0:
            chart = chart[:-1]
        seeds = anchors(chart,anchor_height)
        print('ANCHORS',('reciprocal' if flip else 'direct'),'height',anchor_height,
              'count',len(seeds),'first',seeds[:4],flush=True)
        values = {t for t,_ in seeds}
        if len(chart)<=3 and seeds:
            values.update(conic(chart,seeds[0],height))
        if len(chart)>=4:
            for pt in seeds:
                for _ in range(3):
                    nxt = quartic_tangent(chart,pt)
                    if nxt is None:
                        break
                    pt = nxt
                    values.add(pt[0])
        points.update(t if not flip else 1/t for t in values if not flip or t)
    if len(poly)==5 and poly[1]==poly[3]==0:
        quot = even_quotient(poly,height)
        print('QUOTIENT LIFTS TO T',len(quot),flush=True)
        points.update(quot)
    print('POINT SAMPLE', sorted(points,key=lambda t:(max(abs(t.numerator),t.denominator),t))[:8],flush=True)
    stats = lift_Q(P,layout,points,guided_limit)
    print('LIFT TOTAL','anchor height',anchor_height,'secant slope height',height,
          'tangent steps per anchor',3,dict(stats),flush=True)
    guided(P,layout,1,guided_limit)


if __name__ == '__main__':
    from sys import argv
    experiment('WitnessFourPrimeOddInteriorSearch.log',int(argv[1]),int(argv[2]),int(argv[3]))

