"""Inverse congruences and quartic sections for three separate stars."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt

from sympy import Poly, QQ, Symbol, factorint, isprime

from WitnessCubedTwoFree import form, reconstruct, words
from WitnessFivePrimeOneStar import fourth, ratio, root, unit
from WitnessFourPrimeOddInterior import rank_det, switched
from WitnessFourPrimeTwoSquaredSection import osculate, sqrt_core, square_lift
from WitnessQuarticOddInteriorSearch import completions, split_generators

import WitnessResidualFourBlock as rb

ROWS = ((0,1,1,1),(1,0,1,1),(1,-1,0,1),(1,1,1,-1),(1,1,1,1))
SIGNS = (1,1,1,-1)
MASK = ROWS[3]
ORDER = tuple(range(4))
QGENS = ((5,4),(5,-4))


def coeffs(P,Q,R):
    p,q,r = map(rb.norm,(P,Q,R))
    a,b,c = map(rb.fourth,(P,Q,R))
    return (rb.scale(rb.mul(b,c),p*p),
            rb.scale(rb.mul(a,rb.star(c)),q*q),
            rb.scale(rb.mul(a,b),r*r),
            rb.mul(rb.mul(a,b),c))


def recover(P,Q,R,stats):
    p,q,r = map(rb.norm,(P,Q,R))
    co,mask,signs = coeffs(P,Q,R),MASK,SIGNS
    ds = rb.rational_directions(*form(co,mask,signs))
    reverse = ds is None
    if reverse:
        stats["elimination switched"] += 1
        co,mask,signs = switched(co,mask,signs)
        ds = rb.rational_directions(*form(co,mask,signs))
    if ds is None:
        stats["unresolved double identity"] += 1
        print("DOUBLE IDENTITY",P,Q,R,flush=True)
        return
    if ds:
        stats["rational fibres"] += 1
        stats["rational directions"] += len(ds)
    for direction in ds:
        for z,s,w,t in completions(co,mask,signs,direction,stats):
            centre = p*q*r*s*t
            grid,roots = reconstruct(co,mask,signs,z,w,centre)
            if reverse:
                z,w,s,t = w,z,t,s
            if min(grid)>0 and len(set(grid))==9:
                support = (p,q,r,s,t)
                target = len(set(support))==5 and all(isprime(n) for n in support)
                if target:
                    assert gcd(*roots)==1
                print("FULL TARGET" if target else "FULL BOARD",P,Q,R,support,
                      "S^4",z,"T^4",w,"centre",centre,"entries",grid,"roots",roots,
                      "line sum",sum(grid[:3]),flush=True)
                raise SystemExit(90)
            stats["degenerate grid"] += 1
            yield z,w,grid,roots


def control():
    P,B = (2,1),(3,2)
    R = rb.sq(B)
    Q,S,T = rb.star(R),B,rb.star(B)
    z,w = rb.fourth(S),rb.fourth(T)
    stats = Counter()
    got = next((e for e in recover(P,Q,R,stats) if e[:2]==(z,w)),None)
    assert got and min(got[2])>0 and len(set(got[2]))==3
    assert len({tuple(v*next(x for x in row if x) for v in row) for row in ROWS})==5
    print("PROFILE",ROWS,SIGNS,"minor on the last four rows",rank_det(ROWS[1:]),flush=True)
    print("CONTROL",P,Q,R,"S^4",z,"T^4",w,"roots",got[3],"line sum",sum(got[2][:3]),dict(stats),flush=True)


def chart(Q,R):
    theta,rho = (unit(rb.star(rb.fourth(A)),rb.norm(A)**2) for A in (Q,R))
    c = rb.mul(theta,rho)[0]
    l = Symbol("l")
    K = 1+2*(1-c)*l+2*(1-c)*l*l
    N = 1-K-(l-1)**2
    delta = Poly(4*(l-1)**2*K-N*N,l,domain=QQ)
    poly = tuple(Fraction(int(a.p),int(a.q)) for a in delta.all_coeffs()[::-1])
    return theta,rho,c,delta,poly


def construct(Q,R):
    theta,rho,c,delta,poly = chart(Q,R)
    seeds = {Fraction(-1),2*c-1}
    pts = set(seeds)
    for x in sorted(seeds):
        y = sqrt_core(poly,x)
        assert y is not None
        if y:
            pts.update(osculate(poly,x))
    stats = Counter()
    Ps = set()
    for l in sorted(pts):
        V = rb.mul(rho,rb.mul(theta,rho))
        V = rb.scale(V,1+l)
        V = tuple(a-l*b for a,b in zip(V,rho))
        K = rb.norm(V)
        N = 1-K-(l-1)**2
        y = sqrt_core(poly,l)
        assert y is not None and K and l!=1
        for y in {y,-y}:
            eta = rb.scale(rb.mul(V,(N,y)),1/(2*(l-1)*K))
            assert rb.norm(eta)==1
            stats["rational circle points"] += 1
            if eta[0]==-1:
                stats["axis chart"] += 1
                continue
            t = -eta[1]/(1+eta[0])
            for P in square_lift(t,stats):
                if rb.norm(P) in (rb.norm(Q),rb.norm(R)):
                    stats["overlapping prime P"] += 1
                else:
                    Ps.add(P)
    for P in sorted(Ps):
        print("CONSTRUCTED PRIME P",P,Q,R,rb.norm(P),flush=True)
        for z,w,g,roots in recover(P,Q,R,stats):
            print("DEGENERATE",P,Q,R,z,w,g,roots,flush=True)
    print("CONSTRUCTION",Q,R,"factors",tuple((a.degree(),b) for a,b in delta.factor_list()[1]),
          "seeds",sorted(seeds),"new points",sorted(pts-seeds),"prime P",len(Ps),dict(stats),flush=True)


def local_lifts(P,Q,R):
    p,q,r = map(rb.norm,(P,Q,R))
    details = []
    for A,B,l,corner in ((P,Q,p,True),(Q,P,q,False)):
        i,m = root(A,3),l**3
        X,Z = (pow(ratio(G,i,m),2,m) for G in (B,R))
        xi = pow(A[0]-i*A[1],-4,l)
        h = (X*Z*Z-Z if corner else X-Z)
        if h%(l*l):
            return None
        U = (2*X*Z*Z-Z if corner else Z-2*X)%m
        if not fourth(U,l):
            return None
        base = 1 if corner else Z*Z
        scale = X*X*Z*Z if corner else X*X
        W = (base+(h//(l*l))*pow(xi,-1,l))*pow(scale*U,-1,l)%l
        if not fourth(W,l):
            return None
        d = l*l*xi*(scale*U*W-base)%m
        assert (d-h)%m==0
        details.append((l,h//(l*l)%l,U,W))
    i = root(R,1)
    X,Y = (pow(ratio(A,i,r),2,r) for A in (P,Q))
    U = -2*X%r
    W = -pow(2*X*X*Y,-1,r)%r
    if not (fourth(U,r) and fourth(W,r)):
        return None
    details.append((r,U,W))
    return tuple(details)


def real_noncolliding(co):
    A,B,C = form(co,MASK,SIGNS)
    d = B*B-4*A*C
    if not C or d <= 0 or isqrt(d)**2 == d:
        return False

    def tests(y):
        vs = tuple(rb.scale(z,s) for z,s in zip(words(co,MASK,(1,y)),SIGNS))
        f,_ = rb.signed_errors(vs,ORDER,(1,1,1,1))
        re,im = zip(*(rb.mul(rb.star(f),v) for v in vs))
        return re+im+tuple(im[i]+sgn*im[j] for i,j in combinations(ORDER,2)
                           for sgn in (-1,1))

    for v0,vm,vp in zip(tests(0),tests(-1),tests(1)):
        k,l,m = 2*v0,vp-vm,vp+vm-2*v0
        if C*k == A*m and C*l == B*m:
            return False
    return True


def physical_trial(P,Q,R,stats):
    details = local_lifts(P,Q,R)
    if details is None:
        return
    stats["local at all three fixed primes"] += 1
    co = coeffs(P,Q,R)
    quad = form(co,MASK,SIGNS)
    a,b,c = quad
    delta = b*b-4*a*c
    cert = [(l,tuple(k%l for k in quad)) for l in range(3,132,4)
            if isprime(l) and a%l and pow(delta%l,(l-1)//2,l)==l-1]
    real = real_noncolliding(co)
    print("CANDIDATE",P,Q,R,tuple(map(rb.norm,(P,Q,R))),"local",details,
          "real",real,"certificates",cert,flush=True)
    for z,w,g,roots in recover(P,Q,R,stats):
        print("DEGENERATE",P,Q,R,z,w,g,roots,flush=True)
    return real


def prime_generators(p):
    for x in range(2,isqrt(p)+1):
        m = p-x*x
        y = isqrt(m)
        if 0<y<x and y*y==m:
            yield x,y
            yield x,-y


def inverse(upper):
    rs = tuple(split_generators(upper))
    for Q in QGENS:
        q = rb.norm(Q)
        stats = Counter()
        for R,r in rs:
            if r==q:
                continue
            stats["oriented prime R"] += 1
            xy = rb.mul(R,Q)
            assert all(xy)
            candidates = {int(p) for x in xy for p,e in factorint(abs(x)).items()
                          if e>=2 and p%4==1 and p not in (q,r)}
            stats["square prime factors"] += len(candidates)
            for p in sorted(candidates):
                for P in prime_generators(p):
                    stats["recovered P"] += 1
                    x,y = rb.mul(R,rb.star(P))
                    if x%(q*q) and y%(q*q):
                        continue
                    stats["both squared congruences"] += 1
                    physical_trial(P,Q,R,stats)
        print("INVERSION",Q,(2,upper),dict(stats),flush=True)


def line(a,b,m):
    """Solve a*x+b*y=0 mod m as g divides x and y=c*x/g mod m/g."""
    g = gcd(b,m)
    n = m//g
    return g,n,(-a*pow(b//g,-1,n))%n if n>1 else 0


def lattice(P,Q,upper):
    p,q = map(rb.norm,(P,Q))
    mp,mq = p**(3 if p==5 else 2),q*q
    g,h = Q
    a,b = P
    left = (line(g,-h,mp),line(h,g,mp))
    right = (line(a,b,mq),line(-b,a,mq))
    seen = set()
    stats = Counter()
    first_real = False
    for (g,m,c),(h,n,d) in product(left,right):
        inv = pow(m,-1,n) if n>1 else 0
        period = m*n
        for x in range(max(2,g*h),upper+1):
            if x%(g*h):
                continue
            y0,y1 = c*(x//g)%m,d*(x//h)%n
            start = (y0+m*((y1-y0)*inv%n)+x-1)%period-x+1
            for y in range(start,x,period):
                if not y or (x+y)%2==0 or gcd(x,y)!=1 or (x,y) in seen:
                    continue
                R = (x,y)
                seen.add(R)
                stats["primitive inverse-lattice coordinates"] += 1
                r = rb.norm(R)
                if r in (p,q) or not isprime(r):
                    continue
                stats["prime R"] += 1
                real = physical_trial(P,Q,R,stats)
                if real and not first_real:
                    construct(Q,R)
                    first_real = True
    print("LATTICE",P,Q,(2,upper),"linear charts",left,right,dict(stats),flush=True)


def audit(upper):
    """Check the same box using only the two proved prime-square lines."""
    P = (2,1)
    p = rb.norm(P)
    for Q in QGENS:
        q = rb.norm(Q)
        modulus = q*q
        inv_two = pow(2,-1,modulus)
        stats = Counter()
        for x in range(2,upper+1):
            # For P=2+i the coordinates of R*conj(P) are 2*x+y and 2*y-x.
            residues = {(-2*x)%modulus,(inv_two*x)%modulus}
            for residue in sorted(residues):
                start = (residue+x-1)%modulus-x+1
                for y in range(start,x,modulus):
                    if not y or (x+y)%2==0 or gcd(x,y)!=1:
                        continue
                    R = (x,y)
                    if all(u%(p*p) for u in rb.mul(R,Q)):
                        continue
                    stats["primitive inverse-line coordinates"] += 1
                    r = rb.norm(R)
                    if r in (p,q) or not isprime(r):
                        continue
                    stats["prime R"] += 1
                    directions = rb.rational_directions(*form(coeffs(P,Q,R),MASK,SIGNS))
                    if directions == ():
                        stats["no rational determinant direction"] += 1
                        continue
                    print("UNCERTIFIED BY DETERMINANT",P,Q,R,directions,flush=True)
                    for z,w,g,roots in recover(P,Q,R,stats):
                        print("DEGENERATE",P,Q,R,z,w,g,roots,flush=True)
        print("AUDIT",P,Q,(2,upper),dict(stats),flush=True)


if __name__ == "__main__":
    from sys import argv
    if argv[1]=="construct":
        control()
        construct((5,4),(6,5))
        construct((5,-4),(6,5))
    elif argv[1]=="audit":
        audit(int(argv[2]))
    elif argv[1]=="inverse":
        inverse(int(argv[2]))
    else:
        for Q in QGENS:
            lattice((2,1),Q,int(argv[1]))
