"""Recover the two edge blocks for two doubled corner columns."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, isqrt

from sympy import Poly, Symbol, isprime

from WitnessFivePrimeOneStar import hensel, ratio, root
from WitnessFivePrimeFiveStars import (bounded_vectors, control_prime, crt,
                                      phase_lines, power)
import WitnessResidualFourBlock as rb

SIGNS = (1,1,1,-1)
STAR = (0,0,1,1,2,3)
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


def canonical(e,c):
    if next((a for a in e if a),1)<0:
        return tuple(-a for a in e),1/c
    return e,c


def eliminate(pair,k):
    (e,a),(f,b) = pair
    g = gcd(e[k],f[k])
    if not g:
        return None
    x,y = f[k]//g,-e[k]//g
    return canonical(tuple(x*u+y*v for u,v in zip(e,f)),a**x*b**y)


def constraints(rows):
    bounds = []
    ext = []
    for i in range(6):
        rels = relations(rows,i)
        pool = {canonical(*r) for r in rels}
        pool.update(v for j in range(6) if j!=i if (v:=eliminate(rels,j)))
        ext.append(pool)
        for e,c in pool:
            if not any(e):
                if c!=1:
                    return None
                continue
            bounds.append(((i,),e,c))
    for k,j in ((0,1),(2,3)):
        for e,c in ext[k]&ext[j]:
            if any(e):
                bounds.append(((k,j),e,c))
    return bounds


ROWS = ((0,1,-1,1),(0,1,-1,-1),(1,0,-1,1),(1,0,-1,-1),(1,-1,0,1),(1,1,1,0))
SEEDS = ((2,1),(3,2),(4,1),(5,2),(6,1))
CTRL = (-1,2,-1,1,2,-2)
LOCAL = tuple(relations(ROWS,i) for i in range(6))


def sub(a,b):
    return a[0]-b[0],a[1]-b[1]


def mul_many(blocks):
    z = (1,0)
    for x in blocks:
        z = rb.mul(z,x)
    return z


def coefficients(blocks):
    P,Q,R,S = blocks
    p,q,r,s = map(rb.norm,blocks)
    X,Y,Z,W = map(rb.fourth,blocks)
    return (rb.scale(rb.mul(Z,W),(p*q)**2),
            rb.scale(rb.mul(X,Y),(r*s)**2),
            rb.star(mul_many((X,Y,Z,W))),
            rb.scale(mul_many((X,rb.star(Y),Z,rb.star(W))),-1))


def offsets(A,Z,W,t,u):
    a,b,c,d = A
    return tuple(x[1] for x in (mul_many((a,Z,W)),mul_many((b,rb.star(Z),W)),
                               rb.scale(rb.mul(c,W),t*t),rb.scale(rb.mul(d,Z),u*u)))


def check(A,blocks,Z,W,t,u,stats):
    x,y,z,d = offsets(A,Z,W,t,u)
    if z!=x+y or d!=x-y:
        stats["rejected exact alignment"] += 1
        return None
    p,q,r,s = map(rb.norm,blocks)
    e = p*q*r*s*t*u
    m = e*e
    grid = (m+x,m-z,m+y,m-d,m,m+d,m-y,m+z,m-x)
    roots = tuple(rb.integer_root(v) for v in grid)
    assert all(v is not None for v in roots)
    assert all(sum(grid[i] for i in line)==3*m for line in rb.LINES)
    if min(grid)>0 and len(set(grid))==9:
        norms = (p,q,r,s,t,u)
        target = len(set(norms))==6 and all(isprime(n) for n in norms)
        if target:
            assert gcd(*roots)==1
        print("FULL TARGET" if target else "FULL BOARD","blocks",blocks,"T^4",Z,"U^4",W,
              "norms",norms,"centre root",e,"entries",grid,"roots",roots,
              "line sum",3*m,flush=True)
        raise SystemExit(90)
    stats["degenerate grid"] += 1
    return grid,roots


def section_at(A,Z,N):
    a,b,c,d = A
    az,bz = rb.mul(a,Z),rb.mul(b,rb.star(Z))
    cn = rb.scale(c,N)
    F = sub(sub(cn,az),bz)
    w = rb.star(F)
    J = rb.mul(d,Z)
    v = rb.mul(w,sub(az,bz))[1]
    return v*v-rb.norm(F)*J[1]**2,tuple(rb.mul(w,u) for u in (az,bz,cn)),J


def polynomial(A):
    v = Symbol("v")
    e,_,_ = section_at(A,(1-v*v,2*v),1+v*v)
    return v,Poly(e,v,domain="ZZ").primitive()[1]


def rational_recover(blocks,stats):
    A = coefficients(blocks)
    v,f = polynomial(A)
    if not f:
        stats["identity requiring modular recovery"] += 1
        return
    phases = []
    for g,_ in f.factor_list()[1]:
        if g.degree()==1:
            a,b = map(int,g.all_coeffs())
            n = Fraction(-b,a)
            x,y = n.numerator,n.denominator
            phases.append((y*y-x*x,2*x*y,x*x+y*y))
    if section_at(A,(-1,0),1)[0]==0:
        phases.append((-1,0,1))
    stats["rational unit points"] += len(phases)
    for x,y,n in phases:
        for Z,t in rb.fourth_roots(rb.directions((x,y)),stats,"T"):
            K = t*t
            if (n*Z[0],n*Z[1])!=(K*x,K*y):
                continue
            a,b,c,d = A
            F = sub(sub(rb.scale(c,K),rb.mul(a,Z)),rb.mul(b,rb.star(Z)))
            assert F!=(0,0)
            for W,u in rb.fourth_roots(rb.directions(rb.star(F)),stats,"U"):
                result = check(A,blocks,Z,W,t,u,stats)
                if result:
                    yield Z,W,*result


def control():
    B = (3,2)
    blocks = tuple(power(B,e) for e in CTRL)
    Z,W = map(rb.fourth,blocks[4:])
    stats = Counter()
    got = next((x for x in rational_recover(blocks[:4],stats) if x[:2]==(Z,W)),None)
    assert got and len(set(got[2]))==3 and min(got[2])>0
    print("CONTROL",CTRL,"blocks",blocks,"T^4",Z,"U^4",W,
          "roots",got[3],"line sum",sum(got[2][:3]),dict(stats),flush=True)


def norm_control():
    head = (241,257,233,269)
    upper = isqrt(head[0]*head[1]*head[2]*head[3])
    ends = [n for n in range(upper-1000,upper) if n%8==1 and isprime(n)]
    bounds = constraints(ROWS)
    for t,u in permutations(ends,2):
        X = (*head,t,u)
        assert len(set(X))==6 and all(isprime(n) for n in X)
        for inds,e,c in bounds:
            base = 1
            mixed = 1
            for i,n in enumerate(X):
                if i in inds:
                    base *= n
                mixed *= n**abs(e[i])
            if abs(c)==1:
                # A composite modulus may distribute its prime squares
                # between different factors of the mixed squared coordinate.
                lhs = base**4 if len(inds)==1 else base**2
                rhs = 2*mixed if c==-1 and len(inds)==1 else mixed
                if lhs>=rhs:
                    break
            elif base>mixed*(abs(c.numerator)+c.denominator):
                break
        else:
            print("NORM COMPATIBLE",X,"inequalities",len(bounds),flush=True)
            return
    raise AssertionError("norm-feasible control")


def lifts(p,m,target,k):
    if k<0:
        return lifts(p,m,pow(target,-1,m),-k)
    if k==1:
        return (target%m,)
    return tuple(hensel(p,b,lambda x:x**k-target,lambda x:k*x**(k-1),2)
                 for b in range(1,p) if (b**k-target)%p==0)


def phase_pairs(blocks,i):
    p = rb.norm(blocks[i])
    m,ii = p*p,root(blocks[i],2)
    known = tuple(1 if j==i else pow(ratio(x,ii,m),2,m) for j,x in enumerate(blocks))
    out = []
    for ex,c in LOCAL[i]:
        rhs = c.numerator*pow(c.denominator,-1,m)%m
        for z,a in zip(known,ex):
            rhs = rhs*pow(z,-a,m)%m
        out.append((ex[4],ex[5],rhs))
    (a,b,f),(c,d,g) = out
    assert abs(a)==1 and d==1
    q = 1-a*b*c
    right = g*pow(f,-a*c,m)%m
    pairs = []
    for F in lifts(p,m,right,q):
        E = pow(f*pow(F,-b,m),a,m)
        assert pow(E,a,m)*pow(F,b,m)%m==f
        assert pow(E,c,m)*F%m==g
        if pow(E,(p-1)//2,p)==1 and pow(F,(p-1)//2,p)==1:
            pairs.append((p,ii,E,F))
    return pairs


def module(left,right):
    p,*xs = left
    q,*ys = right
    return ((p*q)**2,*(crt(x,p*p,y,q*q) for x,y in zip(xs,ys)))


def groups(rows,j):
    return tuple(phase_lines(p,ii,(E,F)[j]) for p,ii,E,F in rows)


def replay():
    return (tuple(blocks) for std in permutations(SEEDS,4)
            for blocks in product(*[(x,rb.star(x)) for x in std]))


def crt_search():
    stats = Counter()
    for blocks in replay():
        stats["fixed four"] += 1
        p,q,r,s = map(rb.norm,blocks)
        limit = isqrt(p*q*r*s)
        local = [phase_pairs(blocks,i) for i in range(4)]
        if not all(local):
            continue
        stats["four locally solvable rows"] += 1
        A = coefficients(blocks)
        for rows in product(*local):
            stats["joint branches of both corner modules"] += 1
            Ts,Us = (bounded_vectors(groups(rows,j),limit) for j in (0,1))
            stats["nonaxis T points"] += len(Ts)
            stats["nonaxis U points"] += len(Us)
            for T,U in product(Ts,Us):
                t,u = map(rb.norm,(T,U))
                if len({p,q,r,s,t,u})!=6 or not (isprime(t) and isprime(u)):
                    continue
                stats["prime pairs"] += 1
                check(A,blocks,rb.fourth(T),rb.fourth(U),t,u,stats)
    print("CORNER REPLAY","fixed norms",tuple(map(rb.norm,SEEDS)),dict(stats),flush=True)


def crt_control():
    for blocks in replay():
        local = [phase_pairs(blocks,i) for i in range(4)]
        if not all(local):
            continue
        rows = next(product(*local))
        fixed = tuple(map(rb.norm,blocks))
        T = control_prime(groups(rows,0),fixed)
        U = control_prime(groups(rows,1),(*fixed,rb.norm(T)))
        t,u = map(rb.norm,(T,U))
        a,b = module(*rows[:2]),module(*rows[2:])
        for m,ii,E,F in (a,b):
            assert pow(ratio(T,ii,m),2,m)==E and pow(ratio(U,ii,m),2,m)==F
        x,y,z,d = offsets(coefficients(blocks),rb.fourth(T),rb.fourth(U),t,u)
        err = z-x-y,d-x+y
        assert all(e%(a[0]*b[0])==0 for e in err) and any(err)
        assert t*t>isqrt(a[0]*b[0]) or u*u>isqrt(a[0]*b[0])
        print("CRT CONTROL",blocks,T,U,"norms",(*fixed,t,u),"corner modules",a,b,
              "physical offset errors",err,flush=True)
        return
    raise AssertionError("no locally solvable quadruple")


def sections():
    for blocks in (SEEDS[:4],(*SEEDS[:3],rb.star(SEEDS[3])),
                   (*SEEDS[:3],SEEDS[4])):
        A = coefficients(blocks)
        v,f = polynomial(A)
        e,line,d = section_at(A,(1-v*v,2*v),1+v*v)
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
        for z,w,g,roots in rational_recover(blocks,stats):
            print("DEGENERATE",blocks,z,w,g,roots,flush=True)
        print("SECTION",blocks,"factors",[(g.degree(),k) for g,k in factors],
              "axis",section_at(A,(-1,0),1)[0]==0,"real noncolliding intervals",real,
              "modular obstructions",certs,dict(stats),flush=True)


if __name__=="__main__":
    from sys import argv

    print("PROFILE",ROWS,"projection signs",SIGNS,flush=True)
    norm_control()
    control()
    if argv[1]=="section":
        sections()
    elif argv[1]=="crt":
        crt_control()
        crt_search()
