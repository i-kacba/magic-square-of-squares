"""Two balanced columns at five squarefree primes and two unrestricted blocks."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd

from sympy import Poly, QQ, Symbol, isprime

from WitnessCubedSquaredFour import secant
from WitnessCubedTwoFree import form, power, reconstruct
from WitnessFivePrimeGrouped import circle_points, prime_lift
from WitnessFivePrimeOneStar import (
    MODULI, fourth, modular_directions, ratio, real_noncolliding, root, unit,
)
from WitnessFourPrimeCubedOdd import fourth_residues, hensel
from WitnessFourPrimeOddInterior import rank_det, switched
from WitnessFourPrimeTwoSquaredSection import osculate, sqrt_core
from WitnessQuarticOddInteriorSearch import completions

import WitnessResidualFourBlock as rb

ROWS = ((0,1,1,1),(1,1,0,1),(1,1,1,-1),(1,-1,1,1),(1,1,1,1))
SIGNS = (1,1,1,-1)
MASK = ROWS[3]
FIXTURES = (((2,1),(8,5)),((2,1),(8,-5)),((6,1),(8,3)))


def coeffs(P,Q,R):
    p,q = map(rb.norm,(P,Q))
    x,y,z = map(rb.fourth,(P,Q,R))
    return (rb.scale(rb.mul(y,z),p*p),
            rb.mul(rb.mul(x,y),z),
            rb.scale(rb.mul(x,z),q*q),
            rb.mul(rb.mul(x,y),rb.star(z)))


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


def chart(P,Q):
    p,q = map(rb.norm,(P,Q))
    eta = unit(rb.star(rb.fourth(P)),p*p)
    base = unit(rb.mul(rb.sq(P),rb.star(rb.sq(Q))),p*q)
    n = rb.sq(base)
    k = 2*base[1]
    assert k*k == 2-2*n[0] and k not in (-1,0,1)
    l = Symbol("l")
    d = 1-n[0]
    K2 = 1-2*d*l+2*d*l*l
    N = 1+K2-(1+l)**2
    delta = Poly(4*K2-N*N,l,domain=QQ)
    poly = tuple(Fraction(int(c.p),int(c.q)) for c in delta.all_coeffs()[::-1])
    seeds = {Fraction(1),*((w-1)/(w+1) for w in (k,-k)),*(1/(w-1) for w in (k,-k))}
    return eta,n,delta,poly,seeds


def control():
    P,A = (2,1),(3,2)
    Q,R,S,T = rb.sq(A),A,A,power(rb.star(A),4)
    z,w = rb.fourth(S),rb.fourth(T)
    stats = Counter()
    got = next((e for e in recover(P,Q,R,stats) if e[:2]==(z,w)),None)
    assert got and min(got[2])>0 and len(set(got[2]))==3
    assert len({tuple(v*next(x for x in row if x) for v in row) for row in ROWS})==5
    print("PROFILE",ROWS,SIGNS,"minor on remaining four rows",rank_det(ROWS[1:]),flush=True)
    print("CONTROL",P,Q,R,"S^4",z,"T^4",w,"roots",got[3],"line sum",sum(got[2][:3]),dict(stats),flush=True)


def fixed_targets(P,Q):
    p,q = map(rb.norm,(P,Q))
    ip,iq = root(P,3),root(Q,3)
    X,Y = (pow(ratio(A,i,m**3),2,m**3) for A,i,m in ((Q,ip,p),(P,iq,q)))
    if not (fourth(X,p) and fourth(-Y,q) and fourth(-2*Y,q)):
        return None
    return p,q,ip,iq,X,Y


def construct(P,Q):
    eta,n,delta,poly,seeds = chart(P,Q)
    assert all(sqrt_core(poly,l) is not None for l in seeds)
    print("SECTION",P,Q,"factor degrees",tuple((p.degree(),k) for p,k in delta.factor_list()[1]),
          "seeds",sorted(seeds),flush=True)
    pts = set(seeds)
    smooth = sorted(l for l in seeds if sqrt_core(poly,l))
    for l in smooth:
        pts.update(osculate(poly,l))
    for t,u in zip(smooth[::2],smooth[1::2]):
        for sign in (-1,1):
            pts.update(secant(poly,((t,1,1),(u,2,sign))))
    stats = Counter()
    Rs = set()
    for l in sorted(pts):
        for v in circle_points(n,l,sqrt_core(poly,l)):
            stats["rational circle points"] += 1
            for R in prime_lift(rb.scale(rb.mul(eta,v),-1),stats):
                if rb.norm(R) in (rb.norm(P),rb.norm(Q)):
                    stats["overlapping prime R"] += 1
                else:
                    Rs.add(R)
    for R in sorted(Rs):
        print("CONSTRUCTED PRIME R",P,Q,R,rb.norm(R),flush=True)
        for z,w,g,roots in recover(P,Q,R,stats):
            print("DEGENERATE",P,Q,R,z,w,g,roots,flush=True)
    print("CONSTRUCTION",P,Q,"seed count",len(seeds),"new point count",len(pts-seeds),
          "prime R",len(Rs),dict(stats),flush=True)


def charts(p,k,i,target):
    m = p**k
    result = []
    for a in range(1,p):
        if pow(a,4,p)!=target%p:
            continue
        u = hensel(p,a,lambda x:x**4-target,lambda x:4*x**3,k)
        if (u+1)%p:
            result.append((1,m,(u-1)*pow(i*(u+1),-1,m)%m))
        else:
            c = i*(u+1)*pow(u-1,-1,m)%m
            g = gcd(c,m)
            n = m//g
            result.append((g,n,pow(c//g,-1,n) if n>1 else 0))
    return tuple(result)


def candidates(pp,qq,upper):
    """The chart (g,m,c) means g divides x and y = c*(x/g) modulo m."""
    seen = set()
    for (g,m,c),(h,n,d) in product(pp,qq):
        period = m*n
        inv = pow(m,-1,n) if n>1 else 0
        for x in range(max(2,g*h),upper+1):
            if x%(g*h):
                continue
            y0,y1 = c*(x//g)%m,d*(x//h)%n
            y = (y0+m*((y1-y0)*inv%n)+x-1)%period-x+1
            for y in range(y,x,period):
                if y and (x+y)%2 and gcd(x,y)==1 and (x,y) not in seen:
                    seen.add((x,y))
                    yield x,y


def local_lift(P,Q,R,fixed):
    p,q,ip,iq,X,Y = fixed
    mp,mq = p**3,q**3
    K = pow(ratio(R,ip,mp),4,mp)
    L = pow(ratio(R,iq,mq),4,mq)
    assert (K-X)%(p*p)==(L+2*Y)%(q*q)==0
    tau = (K-X)//(p*p)%p
    xi = pow(P[0]-ip*P[1],-4,p)
    U = (K+X)*pow(2,-1,mp)%mp
    W = (1+tau*pow(2*xi,-1,p))*pow(X,-4,p)%p
    if not fourth(W,p):
        return None
    a = p*p*xi*(X*X*K*U*W-1)%mp
    assert (a-U+X)%mp==(a+U-K)%mp==0
    sig = (L+2*Y)//(q*q)%q
    zeta = pow(Q[0]-iq*Q[1],-4,q)
    V = (Y+L)%mq
    D = (1-sig*pow(zeta,-1,q))*pow(Y*Y*L*V,-1,q)%q
    if not fourth(D,q):
        return None
    c = q*q*zeta*(Y*Y*L*V*D-1)%mq
    assert (c+Y+V)%mq==(L+Y-V)%mq==0
    return ((p,tau,U,W),(q,sig,V,D))


def other_local(P,Q,R):
    r = rb.norm(R)
    i = root(R,1)
    Y,X = (pow(ratio(G,i,r),2,r) for G in (P,Q))
    U = (X-Y)%r
    if not fourth(U,r):
        return None
    W = (Y-U)*pow(Y*Y*X*X*U,-1,r)%r
    return (r,U,W) if fourth(W,r) else None


def search(P,Q,upper,fixed):
    p,q,ip,iq,X,Y = fixed
    kp = 3 if p==5 else 2
    pp,qq = charts(p,kp,ip,X),charts(q,2,iq,-2*Y)
    print("CRT",P,Q,"p chart",pp,"q chart",qq,flush=True)
    stats = Counter()
    for R in candidates(pp,qq,upper):
        stats["primitive CRT coordinates"] += 1
        r = rb.norm(R)
        if r in (p,q) or not isprime(r):
            continue
        stats["prime R"] += 1
        loc = local_lift(P,Q,R,fixed)
        if loc is None:
            continue
        stats["fourth targets at p and q"] += 1
        rl = other_local(P,Q,R)
        if rl is None:
            continue
        stats["local at all three fixed primes"] += 1
        co = coeffs(P,Q,R)
        quad = form(co,MASK,SIGNS)
        a,b,c = quad
        delta = b*b-4*a*c
        certs = [(l,tuple(k%l for k in quad)) for l in range(3,152,4)
                 if isprime(l) and a%l and pow(delta%l,(l-1)//2,l)==l-1]
        print("CANDIDATE",P,Q,R,(p,q,r),loc,rl,"certificate",certs,"quadratic",quad,flush=True)
        if real_noncolliding(co):
            mods = {m:modular_directions(co,m,fourth_residues(m)) for m in MODULI if m not in (p,q,r)}
            print("REAL",P,Q,R,"external fourth directions",mods,flush=True)
        for z,w,g,roots in recover(P,Q,R,stats):
            print("DEGENERATE",P,Q,R,z,w,g,roots,flush=True)
    print("SCAN",P,Q,(2,upper),dict(stats),flush=True)


if __name__ == "__main__":
    from sys import argv
    if argv[1]=="construct":
        control()
    for P,Q in FIXTURES:
        f = fixed_targets(P,Q)
        print("FIXED",P,Q,f,flush=True)
        if f is None:
            continue
        if argv[1]=="construct":
            construct(P,Q)
        else:
            search(P,Q,int(argv[1]),f)
