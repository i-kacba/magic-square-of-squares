"""Constructive two-block recovery at a five-prime, one-balanced corner."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import isqrt

from sympy import Poly, QQ, Symbol, isprime

from WitnessCubedSquaredFour import secant
from WitnessCubedTwoFree import form, power, reconstruct, words
from WitnessFivePrimeGrouped import circle_points, prime_lift, rational_phase
from WitnessFourPrimeCubedOdd import fourth_residues, hensel
from WitnessFourPrimeOddInterior import rank_det, switched
from WitnessFourPrimeTwoSquared import MODULI
from WitnessFourPrimeTwoSquaredSection import osculate, sqrt_core
from WitnessQuarticOddInteriorSearch import completions, split_generators

import WitnessResidualFourBlock as rb

ROWS = ((0,1,1,1),(1,1,1,-1),(1,1,-1,1),(1,-1,1,1),(1,1,1,1))
SIGNS = (1,1,1,-1)
MASK = ROWS[3]
ORDER = tuple(range(4))
FIXTURES = (((2,1),(3,2)),((4,1),(5,2)),((5,2),(5,4)))


def coeffs(P,Q,R):
    p = rb.norm(P)
    X,Y,Z = map(rb.fourth,(P,Q,R))
    return (rb.scale(rb.mul(Y,Z),p*p),
            rb.mul(rb.mul(X,Y),Z),
            rb.mul(rb.mul(X,Y),rb.star(Z)),
            rb.mul(rb.mul(X,rb.star(Y)),Z))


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
                print("FULL TARGET" if target else "FULL BOARD",P,Q,R,support,
                      "S^4",z,"T^4",w,"centre",centre,"entries",grid,"roots",roots,
                      "line sum",sum(grid[:3]),flush=True)
                raise SystemExit(90)
            stats["degenerate grid"] += 1
            yield z,w,grid,roots


def unit(z,n):
    return tuple(Fraction(t,n) for t in z)


def phase_chart(P,Q):
    p,q = map(rb.norm,(P,Q))
    eta = unit(rb.star(rb.fourth(P)),p*p)
    nu = rb.scale(rational_phase(Q),-1)
    n = rb.mul(nu,rb.star(eta))
    k = 2*rb.mul(unit(rb.star(rb.fourth(Q)),q*q),unit(rb.sq(P),p))[0]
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
    P,Q = FIXTURES[0]
    S,T = Q,power(rb.star(Q),3)
    z,w = rb.fourth(S),rb.fourth(T)
    stats = Counter()
    got = next((e for e in recover(P,Q,Q,stats) if e[:2]==(z,w)),None)
    assert got and min(got[2])>0 and len(set(got[2]))==3
    eta,n,_,poly,_ = phase_chart(P,Q)
    assert sqrt_core(poly,Fraction(1))==0
    assert {rb.mul(eta,m) for m in circle_points(n,Fraction(1),Fraction(0))}=={rational_phase(Q)}
    assert len({tuple(v*next(x for x in row if x) for v in row) for row in ROWS})==5
    print("PROFILE",ROWS,SIGNS,"minor from four extreme rows",rank_det(ROWS[1:]),flush=True)
    print("CONTROL",P,Q,"S^4",z,"T^4",w,"roots",got[3],"line sum",sum(got[2][:3]),dict(stats),flush=True)


def construct(P,Q):
    eta,n,delta,poly,seeds = phase_chart(P,Q)
    assert all(sqrt_core(poly,l) is not None for l in seeds)
    print("SECTION",P,Q,"factors",tuple((p.degree(),k) for p,k in delta.factor_list()[1]),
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
        root = sqrt_core(poly,l)
        for mu in circle_points(n,l,root):
            stats["rational circle points"] += 1
            for R in prime_lift(rb.mul(eta,mu),stats):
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


def root(A,k):
    p = rb.norm(A)
    i = -A[0]*pow(A[1],-1,p)%p
    return hensel(p,i,lambda x:x*x+1,lambda x:2*x,k)


def ratio(A,i,m):
    return (A[0]+i*A[1])*pow(A[0]-i*A[1],-1,m)%m


def fourth(x,p):
    return pow(x%p,(p-1)//4,p)==1


def local_star(P,Q,R,i):
    p = rb.norm(P)
    m = p**3
    K,V = (pow(ratio(A,i,m),4,m) for A in (Q,R))
    if (V-K)%(p*p):
        return None
    tau = (V-K)//(p*p)%p
    xi = pow(P[0]-i*P[1],-4,p)
    W = (1-tau*pow(2*xi,-1,p))*pow(K,-3,p)%p
    if not fourth(W,p):
        return None
    U = (V+K)*pow(2,-1,m)%m
    a = p*p*xi*(K*V*U*W-1)%m
    assert (a-U+V)%m == (a+U-K)%m == 0
    return p,tau,U,W


def local_others(P,Q,R):
    q,r = map(rb.norm,(Q,R))
    results = []
    for A,B,l,is_q in ((Q,R,q,True),(R,Q,r,False)):
        i = root(A,1)
        X = pow(ratio(P,i,l),2,l)
        V = pow(ratio(B,i,l),4,l)
        U = (V-X if is_q else V+X)%l
        if not fourth(U,l):
            return None
        W = (X-U if is_q else -X-U)*pow(X*X*V*U,-1,l)%l
        if not fourth(W,l):
            return None
        results.append((l,X,V,U,W))
    return tuple(results)


def modular_directions(co,m,table):
    for z in table:
        f,h = rb.signed_errors(words(co,MASK,z),ORDER,SIGNS)
        if rb.area(f,h)%m:
            continue
        for w in table:
            if rb.mul(w,f)[1]%m == rb.mul(w,h)[1]%m == 0:
                return z,w
    return None


def real_noncolliding(co):
    A,B,C = form(co,MASK,SIGNS)
    d = B*B-4*A*C
    if not C or d <= 0 or isqrt(d)**2 == d:
        return False

    def tests(y):
        cols = tuple(rb.scale(z,s) for z,s in zip(words(co,MASK,(1,y)),SIGNS))
        f,_ = rb.signed_errors(cols,ORDER,(1,1,1,1))
        re,im = zip(*(rb.mul(rb.star(f),v) for v in cols))
        return re+im+tuple(im[i]+sgn*im[j] for i,j in combinations(ORDER,2)
                           for sgn in (-1,1))

    for v0,vm,vp in zip(tests(0),tests(-1),tests(1)):
        k,l,m = 2*v0,vp-vm,vp+vm-2*v0
        if C*k == A*m and C*l == B*m:
            return False
    return True


def search(upper,fixtures=FIXTURES):
    rs = tuple(split_generators(upper))
    table = {m:fourth_residues(m) for m in MODULI}
    built = False
    for P,Q in fixtures:
        p,q = map(rb.norm,(P,Q))
        i = root(P,3)
        stats = Counter()
        for R,r in rs:
            if r in (p,q):
                continue
            stats["prime R"] += 1
            star = local_star(P,Q,R,i)
            if star is None:
                continue
            stats["p cubed fourth directions"] += 1
            rest = local_others(P,Q,R)
            if rest is None:
                continue
            stats["local at all three fixed primes"] += 1
            co = coeffs(P,Q,R)
            quad = form(co,MASK,SIGNS)
            d = quad[1]**2-4*quad[0]*quad[2]
            certs = [(l,tuple(k%l for k in quad)) for l in range(3,152,4)
                     if isprime(l) and quad[0]%l and pow(d%l,(l-1)//2,l)==l-1]
            print("CANDIDATE",P,Q,R,(p,q,r),"local",star,rest,"certificates",certs,flush=True)
            if not built and real_noncolliding(co):
                mods = {m:modular_directions(co,m,d) for m,d in table.items() if m not in (p,q,r)}
                print("REAL",P,Q,R,(p,q,r),"quadratic",quad,"external residues",mods,flush=True)
                built = True
            for z,w,g,roots in recover(P,Q,R,stats):
                print("DEGENERATE",P,Q,R,z,w,g,roots,flush=True)
        print("SCAN",P,Q,(2,upper),dict(stats),flush=True)

def viable_fixed(P,Q):
    q = rb.norm(Q)
    X = pow(ratio(P,root(Q,1),q),2,q)
    units = {pow(x,4,q) for x in range(1,q)}
    for V in units:
        U = (V-X)%q
        if U in units:
            W = (X-U)*pow(X*X*V*U,-1,q)%q
            if W in units:
                return True
    return False


def select(upper):
    rs = tuple(split_generators(upper))
    tested = 0
    eligible = 0
    local = 0
    for P in ((2,1),(3,2),(4,1)):
        p = rb.norm(P)
        i = root(P,3)
        for Q,q in sorted(split_generators(12),key=lambda entry: (entry[1],entry[0])):
            if q==p or q>149:
                continue
            tested += 1
            if not viable_fixed(P,Q):
                continue
            eligible += 1
            for R,r in rs:
                if r in (p,q) or local_star(P,Q,R,i) is None:
                    continue
                other = local_others(P,Q,R)
                if other is None:
                    continue
                local += 1
                if real_noncolliding(coeffs(P,Q,R)):
                    print("SELECTED",P,Q,R,(p,q,r),"tested pairs",tested,"q admissible",eligible,
                          "local triples",local,flush=True)
                    construct(P,Q)
                    search(upper,((P,Q),))
                    return
    print("NO REAL SELECTION","tested pairs",tested,"q admissible",eligible,"local triples",local,flush=True)


if __name__ == "__main__":
    from sys import argv
    if argv[1]=="construct":
        control()
        for P,Q in FIXTURES:
            construct(P,Q)
    elif argv[1]=="select":
        select(int(argv[2]))
    else:
        search(int(argv[1]))
