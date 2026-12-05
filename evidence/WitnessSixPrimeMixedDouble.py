"""Invert the mixed corner and edge moduli for six distinct split primes."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt

from sympy import Poly, Symbol, factorint, isprime

from WitnessFivePrimeOneStar import hensel, ratio, root
from WitnessFivePrimeThreeStars import prime_generators
from WitnessFivePrimeFiveStars import (bounded_vectors, control_prime, crt,
                                      phase_lines, power)
from WitnessQuarticOddInteriorSearch import split_generators

import WitnessResidualFourBlock as rb

ROWS = ((0,1,-1,1),(0,1,1,-1),(1,0,1,1),(1,1,0,1),(1,1,0,-1),(1,1,-1,0))
SIGN = (1,1,1,-1)
STAR = (0,0,1,2,2,3)
PAIRS = (((2,1,1),(3,1,-1)),((2,0,1),(3,0,1)),
         ((1,0,-1),(3,0,2)),((1,0,1),(2,0,2)))
PGENS = ((7,2),(8,3),(8,5),(9,4),(10,3))
ST = ((4,1),(5,4))
CTRL = (-3,-1,-2,1,-1,2)


def mul_all(*xs):
    z = (1,0)
    for x in xs:
        z = rb.mul(z,x)
    return z


def sub(a,b):
    return a[0]-b[0],a[1]-b[1]


def orientations(A):
    return A,rb.star(A)


def relations(i):
    out = []
    for j,k,h in PAIRS[STAR[i]]:
        a,b = ROWS[i][j],ROWS[i][k]
        e = tuple(b*w[k]-a*w[j] if u!=i else 0 for u,w in enumerate(ROWS))
        out.append((e,Fraction(h*SIGN[k]*b*SIGN[j]*a)))
    return tuple(out)


LOCAL = tuple(relations(i) for i in range(6))


def canon(e,c):
    return (tuple(-x for x in e),1/c) if next((x for x in e if x),1)<0 else (e,c)


def norm_control():
    weights = (170,175,185,68,132,132)
    tables = []
    tests = []
    for i,rs in enumerate(LOCAL):
        (e,c),(f,d) = rs
        pool = {canon(*x) for x in rs}
        for j in range(6):
            g = gcd(e[j],f[j])
            if g:
                a,b = f[j]//g,-e[j]//g
                pool.add(canon(tuple(a*x+b*y for x,y in zip(e,f)),c**a*d**b))
        tables.append(pool)
        tests.extend(((i,),e,c) for e,c in pool if any(e))
    for i,j in ((0,1),(3,4)):
        tests.extend(((i,j),e,c) for e,c in tables[i]&tables[j] if any(e))
    failures = []
    for indices,e,c in tests:
        degree = (4 if len(indices)==1 else 2) if abs(c)==1 else 1
        left = degree*sum(weights[i] for i in indices)
        right = sum(abs(a)*w for a,w in zip(e,weights))
        if left>=right:
            failures.append((indices,e,c,left,right))
    print("NORM WEIGHTS",weights,"tests",len(tests),"failures",failures,flush=True)


def coefficients(P,Q,S,T):
    p,q,s,t = map(rb.norm,(P,Q,S,T))
    X,Y,W,V = map(rb.fourth,(P,Q,S,T))
    return (rb.scale(rb.mul(W,V),(p*q)**2),
            mul_all(X,Y,W,V),rb.scale(rb.mul(rb.star(X),Y),(s*t)**2),
            rb.scale(mul_all(X,rb.star(Y),W,rb.star(V)),-1))


def offsets(A,Z,W,r,u):
    a,b,c,d = A
    return tuple(x[1] for x in (mul_all(a,Z,W),rb.scale(rb.mul(b,W),r*r),
                               mul_all(c,Z,rb.star(W)),rb.scale(rb.mul(d,Z),u*u)))


def check(A,head,Z,W,r,u,stats,*,report_mismatch=False):
    x,y,z,d = offsets(A,Z,W,r,u)
    p,q,s,t = map(rb.norm,head)
    e = p*q*r*s*t*u
    m = e*e
    grid = (m+x,m-z,m+y,m-d,m,m+d,m-y,m+z,m-x)
    roots = tuple(rb.integer_root(v) for v in grid)
    sums = tuple(sum(grid[i] for i in line) for line in rb.LINES)
    assert all(h is not None and h*h==v for h,v in zip(roots,grid))
    positive = min(grid)>0
    distinct = len(set(grid))
    if z!=x+y or d!=x-y:
        stats["rejected exact alignment"] += 1
        if report_mismatch:
            print("MISALIGNED BOARD", "roots", roots, "target sum", 3*m,
                  "eight deviations", tuple(v-3*m for v in sums),
                  "positive", positive, "distinct", distinct, flush=True)
        return None
    assert sums==(3*m,)*8
    if positive and distinct==9:
        norms = (p,q,r,s,t,u)
        target = len(set(norms))==6 and all(isprime(n) for n in norms)
        if target:
            assert gcd(*roots)==1
        print("FULL TARGET" if target else "FULL BOARD","head",head,"R^4",Z,"U^4",W,
              "norms",norms,"centre root",e,"entries",grid,"roots",roots,
              "line sum",3*m,flush=True)
        raise SystemExit(90)
    stats["degenerate grid"] += 1
    return grid,roots


def section_at(A,Z,N):
    a,b,c,d = A
    aw,bw,cw = rb.mul(a,Z),rb.scale(b,N),rb.scale(rb.star(rb.mul(c,Z)),-1)
    F = sub(sub(cw,aw),bw)
    w = rb.star(F)
    J = rb.mul(d,Z)
    v = rb.mul(w,sub(aw,bw))[1]
    return v*v-rb.norm(F)*J[1]**2,tuple(rb.mul(w,u) for u in (aw,bw,cw)),J,F


def polynomial(A):
    v = Symbol("v")
    return v,Poly(section_at(A,(1-v*v,2*v),1+v*v)[0],v,domain="ZZ").primitive()[1]


def rational_recover(head,stats):
    A = coefficients(*head)
    v,f = polynomial(A)
    if f.is_zero:
        stats["identity requiring modular recovery"] += 1
        return
    phases = []
    for g,_ in f.factor_list()[1]:
        if g.degree()==1:
            a,b = map(int,g.all_coeffs())
            k = Fraction(-b,a)
            x,y = k.numerator,k.denominator
            phases.append((y*y-x*x,2*x*y,x*x+y*y))
    if section_at(A,(-1,0),1)[0]==0:
        phases.append((-1,0,1))
    stats["rational unit points"] += len(phases)
    for x,y,n in phases:
        for Z,r in rb.fourth_roots(rb.directions((x,y)),stats,"R"):
            K = r*r
            if (n*Z[0],n*Z[1])!=(K*x,K*y):
                continue
            F = section_at(A,Z,K)[3]
            assert F!=(0,0)
            for W,u in rb.fourth_roots(rb.directions(rb.star(F)),stats,"U"):
                result = check(A,head,Z,W,r,u,stats)
                if result:
                    yield Z,W,*result


def control():
    B = (3,2)
    P,Q,R,S,T,U = (power(B,k) for k in CTRL)
    Z,W = map(rb.fourth,(R,U))
    stats = Counter()
    got = next((x for x in rational_recover((P,Q,S,T),stats) if x[:2]==(Z,W)),None)
    assert got and len(set(got[2]))==3 and min(got[2])>0
    print("CONTROL",CTRL,(P,Q,R,S,T,U),"R^4",Z,"U^4",W,
          "roots",got[3],"line sum",sum(got[2][:3]),dict(stats),flush=True)


def phase_target(i,blocks):
    A = blocks[i]
    p = rb.norm(A)
    m,ii = p*p,root(A,2)
    xs = [1 if j in (i,5) else pow(ratio(B,ii,m),2,m)
          for j,B in enumerate(blocks)]
    ys = []
    for e,c in LOCAL[i]:
        h = c.numerator*pow(c.denominator,-1,m)%m
        for z,k in zip(xs,e):
            h = h*pow(z,-k,m)%m
        ys.append((e[5],h))
    target = next(pow(v,e,m) for e,v in ys if abs(e)==1)
    if any((pow(target,e,m)-v)%m for e,v in ys):
        return None
    if pow(target,(p-1)//2,p)!=1:
        return None
    return p,ii,target


def module(left,right):
    p,*xs = left
    q,*ys = right
    return ((p*q)**2,*(crt(x,p*p,y,q*q) for x,y in zip(xs,ys)))


def inverse(upper):
    rs = tuple(split_generators(upper))
    for P0 in PGENS:
        stats = Counter()
        for P,S,T in product(orientations(P0),orientations(ST[0]),orientations(ST[1])):
            p,s,t = map(rb.norm,(P,S,T))
            for R,r in rs:
                if r in (p,s,t):
                    continue
                stats["fixed P,R,S,T"] += 1
                V = mul_all(power(P,2),power(R,3),power(S,3),rb.star(T))
                assert all(V)
                qs = {int(l) for v in V for l,k in factorint(abs(v)).items()
                      if k>=2 and l%4==1 and l not in (p,r,s,t)}
                for q in sorted(qs):
                    stats["inverted prime Q"] += 1
                    for Q in prime_generators(q):
                        stats["oriented Q"] += 1
                        blocks = P,Q,R,S,T,None
                        edge = tuple(phase_target(i,blocks) for i in (3,4))
                        if None in edge:
                            continue
                        stats["doubled edge both equations"] += 1
                        m,n = p*q,s*t
                        if r**7>m**3*n**2:
                            stats["rejected by norm"] += 1
                            continue
                        corner = tuple(phase_target(i,blocks) for i in (0,1))
                        if None in corner:
                            continue
                        stats["both mixed modules"] += 1
                        limit = isqrt(isqrt(m*r))
                        Us = bounded_vectors(tuple(phase_lines(*x) for x in corner+edge),limit)
                        stats["nonaxis U points"] += len(Us)
                        print("MIXED FIBRE",P,Q,R,S,T,module(*corner),module(*edge),Us,flush=True)
                        for U in Us:
                            u = rb.norm(U)
                            if u in (p,q,r,s,t) or not isprime(u):
                                continue
                            stats["prime U"] += 1
                            check(coefficients(P,Q,S,T),(P,Q,S,T),
                                  rb.fourth(R),rb.fourth(U),r,u,stats)
        print("INVERSION",P0,"R real <=",upper,dict(stats),flush=True)


def local_control():
    P,S,T = (2,1),*ST
    p,s,t = map(rb.norm,(P,S,T))
    for R,r in split_generators(8):
        if r in (p,s,t):
            continue
        ii,m = root(P,2),p*p
        Z,W,V = (pow(ratio(A,ii,m),2,m) for A in (R,S,T))
        kv = -pow(Z*W*V,-1,m)%m
        qs = tuple(hensel(p,b,lambda z:z**4-kv,lambda z:4*z**3,2)
                   for b in range(1,p) if (b**4-kv)%p==0)
        if not qs:
            continue
        qrows = [tuple((1-b,(1+b)*ii,m) for b in qs)]
        for A,j in ((S,s),(T,t)):
            ih,jj = root(A,2),j*j
            target = -pow(ratio(R,ih,jj)*pow(ratio(P,ih,jj),-1,jj),2,jj)%jj
            qrows.append(phase_lines(j,ih,target))
        Q = control_prime(qrows,(p,r,s,t))
        q = rb.norm(Q)
        blocks = P,Q,R,S,T,None
        pa,sa,ta = (phase_target(i,blocks) for i in (0,3,4))
        assert pa and sa and ta
        U = control_prime(tuple(phase_lines(*h) for h in (pa,sa,ta)),(p,q,r,s,t))
        u = rb.norm(U)
        A = coefficients(P,Q,S,T)
        a,b,c,d = offsets(A,rb.fourth(R),rb.fourth(U),r,u)
        e = c-a-b,d-a+b
        assert all(g%(p*s*t)**2==0 for g in e) and any(e)
        assert any(g%q**2 for g in e)
        print("LOCAL CONTROL",P,Q,R,S,T,U,"norms",(p,q,r,s,t,u),
              "edge module",module(sa,ta),"p component",pa,"errors",e,flush=True)
        assert check(A,(P,Q,S,T),rb.fourth(R),rb.fourth(U),r,u,Counter(),
                     report_mismatch=True) is None
        return
    raise AssertionError("no local control")


def full_local_control():
    """Construct both missing blocks in all four split components."""
    P,Q,S,T = (2,1),(5,2),*ST
    p,q,s,t = map(rb.norm,(P,Q,S,T))
    rrows = []
    for A,n in ((P,p),(Q,q),(S,s),(T,t)):
        ii,m = root(A,2),n*n
        if n==p:
            Y,W,V = (pow(ratio(B,ii,m),2,m) for B in (Q,S,T))
            target,k = -pow(Y*Y*W*V,-1,m)%m,2
        elif n==q:
            X,W,V = (pow(ratio(B,ii,m),2,m) for B in (P,S,T))
            target,k = V*pow(X*X*W**3,-1,m)%m,6
        else:
            X,Y = (pow(ratio(B,ii,m),2,m) for B in (P,Q))
            target,k = -X*Y%m,2
        roots = (hensel(n,b,lambda z:z**k-target,lambda z:k*z**(k-1),2)
                 for b in range(1,n) if (b**k-target)%n==0)
        rrows.append(tuple((1-b,(1+b)*ii,m) for b in roots))
    R = control_prime(rrows,(p,q,s,t))
    r = rb.norm(R)
    blocks = P,Q,R,S,T,None
    corner = tuple(phase_target(i,blocks) for i in (0,1))
    edge = tuple(phase_target(i,blocks) for i in (3,4))
    assert None not in corner+edge
    U = control_prime(tuple(phase_lines(*a) for a in corner+edge),(p,q,r,s,t))
    u = rb.norm(U)
    for modulus,ii,F in (module(*corner),module(*edge)):
        assert pow(ratio(U,ii,modulus),2,modulus)==F
    A = coefficients(P,Q,S,T)
    Z,W = rb.fourth(R),rb.fourth(U)
    a,b,c,d = offsets(A,Z,W,r,u)
    e = c-a-b,d-a+b
    assert all(x%(p*q*s*t)**2==0 for x in e)
    assert r**7>(p*q)**3*(s*t)**2
    print("BOTH MODULES CONTROL",P,Q,R,S,T,U,"norms",(p,q,r,s,t,u),
          "corner",module(*corner),"edge",module(*edge),"errors",e,flush=True)
    assert check(A,(P,Q,S,T),Z,W,r,u,Counter(),report_mismatch=True) is None


def sections():
    for head in (((8,3),(8,5),*ST),((8,3),(8,-5),*ST),((7,2),(8,5),*ST)):
        A = coefficients(*head)
        v,f = polynomial(A)
        e,line,d,_ = section_at(A,(1-v*v,2*v),1+v*v)
        a,b,c = (u[1] for u in line)
        offs = (a,b,c,a-b)
        tests = tuple(u[0] for u in line)+(d[0],)+offs+tuple(
            offs[i]+sign*offs[j] for i,j in combinations(range(4),2) for sign in (-1,1))
        certs = []
        for l in (3,7,11,19,23,31,43,47,59,67,71,79,83,103):
            circle = ((x,y) for x,y in product(range(l),repeat=2) if (x*x+y*y)%l==1)
            if all(section_at(A,(x,y),1)[0]%l for x,y in circle):
                certs.append(l)
        factors = f.factor_list()[1]
        real = []
        for g,_ in factors:
            if all(Poly(x,v,domain="ZZ").rem(g)!=0 for x in tests):
                real.extend(g.intervals())
        stats = Counter()
        for z,w,g,roots in rational_recover(head,stats):
            print("DEGENERATE",head,z,w,g,roots,flush=True)
        print("SECTION",head,"factors",[(g.degree(),k) for g,k in factors],
              "axis",section_at(A,(-1,0),1)[0]==0,"real noncolliding intervals",real,
              "modular obstructions",certs,dict(stats),flush=True)


if __name__=="__main__":
    from sys import argv

    print("PROFILE",ROWS,"projection signs",SIGN,flush=True)
    norm_control()
    control()
    if argv[1]=="section":
        sections()
    elif argv[1]=="inverse":
        inverse(int(argv[2]))
    elif argv[1]=="local":
        local_control()
        full_local_control()

