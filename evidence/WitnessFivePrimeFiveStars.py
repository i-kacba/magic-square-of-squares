"""Two balanced factors in a corner, with independent Gaussian rows."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, isqrt

from sympy import Poly, Symbol, factorint, integer_nthroot, isprime

from WitnessFivePrimeOneStar import hensel, ratio, root
from WitnessFivePrimeFourStars import basis
from WitnessFivePrimeThreeStars import prime_generators
from WitnessQuarticOddInteriorSearch import split_generators

import WitnessResidualFourBlock as rb

SIGNS = (1,1,1,-1)
STAR = (0,0,1,2,3)
COMPARISONS = (((2,1,1),(3,1,-1)),((2,0,1),(3,0,1)),
               ((1,0,-1),(3,0,2)),((1,0,1),(2,0,2)))


def relations(rows,i):
    out = []
    for j,k,h in COMPARISONS[STAR[i]]:
        a,b = rows[i][j],rows[i][k]
        e = tuple(b*w[k]-a*w[j] if u!=i else 0 for u,w in enumerate(rows))
        c = h*SIGNS[k]*b*SIGNS[j]*a
        out.append((e,Fraction(c)))
    return tuple(out)


def eliminate(pair,k):
    (e,a),(f,b) = pair
    g = gcd(e[k],f[k])
    if not g:
        return None
    x,y = f[k]//g,-e[k]//g
    return tuple(x*u+y*v for u,v in zip(e,f)),a**x*b**y


ROWS = ((0,1,1,-1),(0,1,-1,1),(1,0,1,1),(1,-1,0,1),(1,1,-1,0))
CONTROL = (-1,-3,-4,2,2)
LOG_WEIGHTS = (15,15,12,20,20)
LOCAL = tuple(relations(ROWS,i) for i in range(5))
SEEDS = ((2,1),(3,2),(4,1),(5,2))


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def sub(a,b):
    return a[0]-b[0],a[1]-b[1]


def power(z,n):
    if n<0:
        return power(rb.star(z),-n)
    out = (1,0)
    for _ in range(n):
        out = rb.mul(out,z)
    return out


def orient(z,sign):
    return z if sign==1 else rb.star(z)


def coeffs(P,Q,R):
    p,q,r = map(rb.norm,(P,Q,R))
    pp,qq,rr = map(rb.fourth,(P,Q,R))
    return (rb.scale(rr,(p*q)**2),rb.scale(rb.mul(pp,qq),r*r),
            rb.mul(rb.mul(pp,orient(qq,ROWS[1][2])),orient(rr,ROWS[2][2])),
            rb.scale(rb.mul(rb.mul(rb.star(pp),qq),orient(rr,ROWS[2][3])),-1))


def with_last(A,T):
    a,b,c,d = A
    z = rb.fourth(T)
    return (rb.mul(a,z),rb.mul(b,orient(z,ROWS[4][1])),
            rb.mul(c,orient(z,ROWS[4][2])),rb.scale(d,rb.norm(T)**2))


def recover(P,Q,R,T,stats):
    a,b,c,d = with_last(coeffs(P,Q,R),T)
    # The second physical equation has zero constant coefficient in S^4 / s^2.
    H = a[1]-b[1]-d[1],a[0]-ROWS[3][1]*b[0]-ROWS[3][3]*d[0]
    assert H!=(0,0)
    direction = rb.directions((-H[1],H[0]))
    p,q,r,t = map(rb.norm,(P,Q,R,T))
    for Z,s in rb.fourth_roots(direction,stats,"S"):
        K = s*s
        raw = (rb.mul(a,Z),rb.mul(b,orient(Z,ROWS[3][1])),rb.scale(c,K),rb.mul(d,orient(Z,ROWS[3][3])))
        x,y,z,w = (u[1] for u in raw)
        assert w==x-y
        if z!=x+y:
            stats["fourth powers failing first equation"] += 1
            continue
        m = (p*q*r*s*t)**2
        grid = (m+x,m-z,m+y,m-w,m,m+w,m-y,m+z,m-x)
        roots = tuple(rb.integer_root(v) for v in grid)
        assert all(v is not None for v in roots)
        assert all(sum(grid[i] for i in line)==3*m for line in rb.LINES)
        if min(grid)>0 and len(set(grid))==9:
            norms = (p,q,r,s,t)
            target = len(set(norms))==5 and all(isprime(n) for n in norms)
            if target:
                assert gcd(*roots)==1
            print("FULL TARGET" if target else "FULL BOARD",P,Q,R,T,"S^4",Z,
                  "norms",norms,"entries",grid,"roots",roots,"line sum",3*m,flush=True)
            raise SystemExit(90)
        stats["degenerate grid"] += 1
        yield Z,grid,roots


def control():
    B = (3,2)
    P,Q,R,S,T = (power(B,k) for k in CONTROL)
    stats = Counter()
    got = next((x for x in recover(P,Q,R,T,stats) if x[0]==rb.fourth(S)),None)
    assert got and min(got[1])>0 and len(set(got[1]))==3
    print("PROFILE",ROWS,"projection signs",(1,1,1,-1),flush=True)
    print("CONTROL",P,Q,R,S,T,"S^4",got[0],"roots",got[2],
          "line sum",sum(got[1][:3]),dict(stats),flush=True)


def phase_target(i,blocks):
    """Determine the phase of S modulo the square of a different prime."""
    A = blocks[i]
    p = rb.norm(A)
    m,ii = p*p,root(A,2)
    xs = [1 if j in (i,3) else pow(ratio(B,ii,m),2,m) for j,B in enumerate(blocks)]
    ys = []
    for e,c in LOCAL[i]:
        h = c.numerator*pow(c.denominator,-1,m)%m
        for z,k in zip(xs,e):
            h = h*pow(z,-k,m)%m
        ys.append((e[3],h))
    g = next(pow(v,e,m) for e,v in ys if abs(e)==1)
    if any((pow(g,e,m)-v)%m for e,v in ys) or pow(g,(p-1)//2,p)!=1:
        return None
    return ii,g


def crt(a,m,b,n):
    return a+m*((b-a)*pow(m,-1,n)%n)


def corner_pair(P,Q,R,T):
    blocks = P,Q,R,None,T
    p,q = map(rb.norm,(P,Q))
    u,v = phase_target(0,blocks),phase_target(1,blocks)
    if u is None or v is None:
        return None
    return (crt(u[0],p*p,v[0],q*q),crt(u[1],p*p,v[1],q*q),(p*q)**2)


def inverse(upper):
    e,c = eliminate(LOCAL[2],3)
    assert e[3]==e[2]==0 and c in (1,-1) and any(e)
    print("INVERSION WORD",e,"target",c,flush=True)
    for P0,Q0 in permutations(SEEDS,2):
        p,q = map(rb.norm,(P0,Q0))
        totals = Counter()
        for P,Q in product((P0,rb.star(P0)),(Q0,rb.star(Q0))):
            stats = Counter()
            for T,t in split_generators(upper):
                if t in (p,q):
                    continue
                stats["oriented T"] += 1
                V = rb.mul(rb.mul(power(P,e[0]),power(Q,e[1])),power(T,e[4]))
                a,b = V
                pair = (a,b) if c==1 else (a-b,a+b)
                assert all(pair)
                norms = {int(l) for w in pair for l,k in factorint(abs(w)).items()
                         if k>=2 and l%4==1 and l not in (p,q,t)}
                for r in sorted(norms):
                    stats["inverted prime R"] += 1
                    for R in prime_generators(r):
                        stats["oriented R"] += 1
                        corners = corner_pair(P,Q,R,T)
                        if corners is None:
                            continue
                        stats["two compatible corner phases"] += 1
                        blocks = P,Q,R,None,T
                        ps = {i:phase_target(i,blocks) for i in (2,4)}
                        if any(h is None for h in ps.values()):
                            continue
                        print("CONSTRUCTED FIBRE",P,Q,R,T,"norms",(p,q,r,t),
                              "corner CRT",corners,"other targets",ps,flush=True)
                        stats["independent fibres"] += 1
                        for z,g,roots in recover(P,Q,R,T,stats):
                            # The lifted S^4 is primitive. Its normalized phase
                            # is (S^+/S^-)^2, so the two corner conditions agree.
                            s = isqrt(isqrt(rb.norm(z)))
                            if s not in (p,q,r,t):
                                ii,v,m = corners
                                assert (ratio(z,ii,m)-v*v)%m==0
                            print("DEGENERATE",P,Q,R,T,z,g,roots,flush=True)
            totals.update(stats)
        print("INVERSE",p,q,"T real <=",upper,dict(totals),flush=True)


def phase_lines(p,ii,target):
    m = p*p
    roots = (hensel(p,b,lambda x:x*x-target,lambda x:2*x,2)
             for b in range(1,p) if (b*b-target)%p==0)
    return tuple((1-b,(1+b)*ii,m) for b in roots)


def t_slopes(P,Q,R):
    """Solve the remaining phase equations at p, q and r as lines on T."""
    blocks = P,Q,R
    groups = []
    for i,A in enumerate(blocks):
        p = rb.norm(A)
        ii,m = root(A,2),p*p
        e,c = eliminate(LOCAL[i],3)
        assert e[i]==e[3]==0 and abs(e[4])==1
        target = c.numerator*pow(c.denominator,-1,m)%m
        for j,B in enumerate(blocks):
            if j!=i:
                target = target*pow(ratio(B,ii,m),-2*e[j],m)%m
        target = pow(target,e[4],m)
        groups.append(phase_lines(p,ii,target))
    return groups


def bounded_vectors(groups,norm_bound):
    """Enumerate all points in the norm disk in each exact lattice basis."""
    found = set()
    for lines in product(*groups):
        U,V = basis(lines)
        det = abs(rb.area(U,V))
        umax = isqrt(norm_bound*rb.norm(V))//det
        vmax = isqrt(norm_bound*rb.norm(U))//det
        for u,v in product(range(-umax,umax+1),range(-vmax,vmax+1)):
            x,y = add(rb.scale(U,u),rb.scale(V,v))
            if 0<abs(y)<x and x*x+y*y<=norm_bound:
                found.add((x,y))
    return sorted(found)


def bounded(p_limit):
    P0 = next(z for z in SEEDS if rb.norm(z)==p_limit)
    p = p_limit
    qmax = isqrt(isqrt(4*p**8))
    stats = Counter()
    for Q,q in split_generators(isqrt(qmax)):
        if q==p or q>qmax:
            continue
        stats["oriented Q"] += 1
        m = p*q
        rmax = integer_nthroot(4*m**3,7)[0]
        for R,r in split_generators(isqrt(rmax)):
            if r in (p,q) or r>rmax:
                continue
            for P in (P0,rb.star(P0)):
                stats["oriented first triples"] += 1
                Ts = bounded_vectors(t_slopes(P,Q,R),isqrt(m*r))
                stats["nonaxis T lattice points in disk"] += len(Ts)
                for T in Ts:
                    t = rb.norm(T)
                    if t in (p,q,r) or not isprime(t):
                        continue
                    stats["prime T"] += 1
                    corners = corner_pair(P,Q,R,T)
                    if corners is None:
                        continue
                    stats["two compatible corner phases"] += 1
                    blocks = P,Q,R,None,T
                    if any(phase_target(i,blocks) is None for i in (2,4)):
                        continue
                    stats["independent fibres"] += 1
                    print("BOUNDED FIBRE",P,Q,R,T,"norms",(p,q,r,t),"CRT",corners,flush=True)
                    for z,g,roots in recover(P,Q,R,T,stats):
                        print("DEGENERATE",P,Q,R,T,z,g,roots,flush=True)
    print("BOUNDED",p,"q max",qmax,dict(stats),flush=True)


def control_prime(groups,used):
    for lines in product(*groups):
        U,V = basis(lines)
        for u,v in product(range(-3,4),repeat=2):
            x,y = add(rb.scale(U,u),rb.scale(V,v))
            if abs(y)>abs(x):
                x,y = y,-x
            if x<0:
                x,y = -x,-y
            n = x*x+y*y
            if 0<abs(y)<x and n not in used and isprime(n):
                return x,y
    raise AssertionError("positive CRT control")


def crt_control():
    P,Q,R = (2,1),(3,2),(4,1)
    p,q,r = map(rb.norm,(P,Q,R))
    T = control_prime(t_slopes(P,Q,R),(p,q,r))
    t = rb.norm(T)
    blocks = P,Q,R,None,T
    corner = corner_pair(P,Q,R,T)
    assert corner is not None
    h = [phase_target(i,blocks) for i in range(3)]
    assert all(v is not None for v in h)
    S = control_prime([phase_lines(n,*v) for n,v in zip((p,q,r),h)],(p,q,r,t))
    ii,g,m = corner
    assert pow(ratio(S,ii,m),2,m)==g
    Z,K = rb.fourth(S),rb.norm(S)**2
    A,B,C,D = with_last(coeffs(P,Q,R),T)
    a,b,c,d = (x[1] for x in (rb.mul(A,Z),rb.mul(B,rb.star(Z)),rb.scale(C,K),rb.mul(D,Z)))
    error = c-a-b,d-a+b
    assert all(e%(p*q*r)**2==0 for e in error) and any(error)
    assert t*t>p*q*r
    print("CRT CONTROL",P,Q,R,S,T,"norms",(p,q,r,rb.norm(S),t),
          "double-corner phase",corner,"offset errors",error,flush=True)


def section_values(C,Z,N):
    a,b,c,d = C
    az,bz = rb.mul(a,Z),rb.mul(b,orient(Z,ROWS[3][1]))
    if ROWS[4][1]==-1:
        bz = rb.scale(rb.star(bz),-1)
    cn = rb.scale(c,N) if ROWS[4][2]==1 else rb.scale(rb.star(c),-N)
    f = sub(sub(cn,az),bz)
    w = rb.star(f)
    h = rb.mul(w,sub(az,bz))[1]
    dz = rb.mul(d,orient(Z,ROWS[3][3]))
    e = h*h-rb.norm(f)*dz[1]**2
    return e,tuple(rb.mul(w,u) for u in (az,bz,cn)),dz


def section():
    P,Q = (2,1),(3,2)
    t = Symbol("t")
    for R in ((8,3),(10,1),(11,4),(12,5)):
        if not isprime(rb.norm(R)):
            continue
        C = coeffs(P,Q,R)
        e,line,d = section_values(C,(1-t*t,2*t),1+t*t)
        poly = Poly(e,t,domain="ZZ").primitive()[1]
        factors = poly.factor_list()[1]
        a,b,c = (u[1] for u in line)
        offsets = (a,b,c,a-b)
        tests = tuple(u[0] for u in line)+(d[0],)+offsets+tuple(
            offsets[i]+sgn*offsets[j] for i,j in combinations(range(4),2) for sgn in (-1,1))
        certs = []
        for ell in (3,7,11,19,23,31,43,47,59,67,71,79,83,103,127):
            residues = {(x,y) for x,y in product(range(ell),repeat=2) if (x*x+y*y)%ell==1}
            if all(section_values(C,(x,y),1)[0]%ell for x,y in residues):
                certs.append(ell)
        real = []
        for f,mul in factors:
            if all(not Poly(g,t,domain="ZZ").rem(f) == 0 for g in tests):
                real.extend(f.intervals())
        print("SECTION",P,Q,R,"degree",poly.degree(),"degree and multiplicity",
              [(f.degree(),m) for f,m in factors],"axis",section_values(C,(-1,0),1)[0]==0,
              "real noncolliding intervals",real,"local obstructing primes",certs,flush=True)


if __name__=="__main__":
    from sys import argv

    for i,rs in enumerate(LOCAL):
        for e,c in rs+tuple(x for j in range(5) if j!=i if (x:=eliminate(rs,j))):
            if any(e):
                assert (4 if abs(c)==1 else 1)*LOG_WEIGHTS[i] < sum(
                    abs(a)*b for a,b in zip(e,LOG_WEIGHTS))
    print("LOCAL",LOCAL,"LOG WEIGHTS",LOG_WEIGHTS,flush=True)
    control()
    if argv[1]=="inverse":
        inverse(int(argv[2]))
    elif argv[1]=="crt-control":
        crt_control()
    elif argv[1]=="bounded":
        for p in map(int,argv[2:]):
            bounded(p)
    else:
        section()
