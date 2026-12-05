"""Invert the two corner and two edge congruences by Gaussian lattices."""
from collections import Counter
from itertools import combinations, product
from math import gcd, isqrt

from sympy import factorint, isprime

from WitnessFivePrimeOneStar import hensel, ratio, root
from WitnessFivePrimeThreeStars import prime_generators
from WitnessQuarticOddInteriorSearch import split_generators
import WitnessResidualFourBlock as rb

ROWS = ((0,1,1,-1),(1,0,1,1),(1,-1,0,-1),(1,1,1,0),(1,1,1,1))
COMPARISONS = (((1,2),(1,3)),((0,2),(0,3)),((0,1),),((0,1),))
QGENS = ((2,1),(3,2),(5,2))
SGENS = ((4,1),(5,4))


def inequality(row, j, k, profile):
    a,b = profile[row][j],profile[row][k]
    return tuple(abs(a*w[j]-b*w[k]) if i!=row else 0 for i,w in enumerate(profile))


def obstruction(profile):
    tight = [tuple({i for i,n in enumerate(e) if n} for j,k in compares
                   if sum(e:=inequality(row,j,k,profile))==2)
             for row,compares in enumerate(COMPARISONS)]
    remaining = set(range(4))
    while remaining:
        next_set = {i for i in remaining if any(t<=remaining for t in tight[i])}
        if next_set==remaining:
            return tuple(sorted(remaining))
        remaining = next_set
    return ()


def orientations():
    rows = []
    for j in range(5):
        row = []
        size = 4-(j<4)
        for tail in product((-1,1),repeat=size-1):
            values = list((1,*tail))
            if j<4:
                values.insert(j,0)
            row.append(tuple(values))
        rows.append(row)
    stats = Counter()
    for profile in product(*rows):
        stats[bool(obstruction(profile))] += 1
    unflipped = tuple(tuple(abs(a) for a in row) for row in ROWS)
    first_flip = ((0,1,1,1),ROWS[1],(1,-1,0,1),*ROWS[3:])
    second_flip = (ROWS[0],ROWS[1],(1,-1,0,1),*ROWS[3:])
    assert not obstruction(first_flip) and not obstruction(second_flip)
    print("FIRST FLIP",first_flip,"independent corner and edge bound",flush=True)
    print("SECOND FLIP",second_flip,"independent corner and two edge bounds",flush=True)
    assert obstruction(unflipped) and not obstruction(ROWS)
    print("ORIENTATIONS",len(rows[0])**4*len(rows[-1]),
          "cycle",stats[True],"open to these bounds",stats[False],flush=True)
    print("UNFLIPPED",unflipped,"closed set",obstruction(unflipped),flush=True)
    bounds = tuple(tuple(inequality(row,j,k,ROWS) for j,k in compares)
                   for row,compares in enumerate(COMPARISONS))
    test = (1,1,2,2,1)
    assert all(2*test[i]<sum(a*b for a,b in zip(test,e))
               for i,rs in enumerate(bounds) for e in rs)
    print("OPEN",ROWS,"exponents",bounds,"strict log weights",test,flush=True)


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def sub(a,b):
    return a[0]-b[0],a[1]-b[1]


def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]


def reduce_basis(U,V):
    while True:
        n = rb.norm(U)
        if n>rb.norm(V):
            U,V = V,U
            continue
        mu = (2*dot(U,V)+n)//(2*n)
        if not mu or 2*abs(dot(U,V))==n:
            return U,V
        V = sub(V,rb.scale(U,mu))


def basis(lines):
    U,V = (1,0),(0,1)
    index = 1
    for a,b,m in lines:
        c,d = dot((a,b),U),dot((a,b),V)
        if gcd(d,m)!=1:
            U,V,c,d = V,U,d,c
        t = -c*pow(d,-1,m)%m
        U,V = reduce_basis(add(U,rb.scale(V,t)),rb.scale(V,m))
        index *= m
        assert abs(rb.area(U,V))==index
    assert all(dot((a,b),X)%m==0 for a,b,m in lines for X in (U,V))
    return U,V


def lattice_points(line_groups,radius):
    out = set()
    for lines in product(*line_groups):
        U,V = basis(lines)
        for u,v in product(range(-radius,radius+1),repeat=2):
            x,y = add(rb.scale(U,u),rb.scale(V,v))
            if not x or not y or gcd(x,y)!=1 or (x+y)%2==0:
                continue
            if abs(y)>abs(x):
                x,y = y,-x
            out.add((x,y) if x>0 else (-x,-y))
    return sorted(out)


def prime_points(points, used, stats, name, mod8=False):
    for A in points:
        a = rb.norm(A)
        if a in used or (mod8 and a%8!=1):
            continue
        if not isprime(a):
            continue
        stats[name] += 1
        yield A,a


def product_line(A,a,b,m):
    x,y = A
    return a*x+b*y,-a*y+b*x,m


def coordinate_lines(A,m):
    return product_line(A,1,0,m),product_line(A,0,1,m)


def corner_slopes(Q,S):
    q = rb.norm(Q)
    modulus = q*q
    i = root(Q,2)
    U = pow(ratio(S,i,modulus),2,modulus)
    values = (hensel(q,b,lambda x:U*x**6+1,lambda x:6*U*x**5,2)
              for b in range(1,q) if (U*b**6+1)%q==0)
    return tuple((1-b,(1+b)*i,modulus) for b in values)


def leading_at_r(P,Q,R,S):
    r = rb.norm(R)
    modulus = r*r
    i = root(R,2)
    X,Y,U = (pow(ratio(A,i,modulus),2,modulus) for A in (P,Q,S))
    if (2*X*X*U-Y)%modulus:
        return False
    W = 4*pow(X*pow(Y,-1,r),3,r)%r
    return pow(W,(r-1)//4,r)==1


def edge_lines(A,i,m):
    # 2*P*Q = ±conj(P*Q) in the chosen component.
    return product_line(A,1,3*i,m),product_line(A,3,i,m)


def edge_slopes(P,S):
    s = rb.norm(S)
    modulus = s*s
    i = root(S,2)
    b = next(k for k in range(s) if (k*k-2)%s==0)
    beta = (b-s*((b*b-2)//s)*pow(2*b,-1,s))%modulus
    assert beta*beta%modulus==2
    return tuple(product_line(rb.star(P),1-t,(1+t)*i,modulus)
                 for t in (beta,-beta))


def coeffs(P,Q,R):
    p,q,r = map(rb.norm,(P,Q,R))
    U,V,W = map(rb.fourth,(P,Q,R))
    return (rb.scale(rb.mul(V,W),p*p),
            rb.scale(rb.mul(U,rb.star(W)),q*q),
            rb.scale(rb.mul(U,V),r*r),
            rb.scale(rb.mul(rb.mul(rb.star(U),V),rb.star(W)),-1))


def errors(C):
    a,b,c,d = C
    return sub(sub(c,a),b),sub(b,a)


def section(C):
    F,J = errors(C)
    d = C[3]
    assert F[0]%2 and d[0]%2
    u,v,k = rb.area(F,d),rb.area((-F[1],F[0]),d),-rb.area(F,J)
    N = u*u+v*v
    assert N>0
    return F,u,v,k,N,N-k*k


def words(C,Z,K,W):
    return tuple(rb.mul(W,rb.mul(c,Z)) for c in C[:3])+(rb.mul(W,rb.scale(C[3],K)),)


def recover(P,Q,R,C,data,stats):
    F,u,v,k,N,delta = data
    d = rb.integer_root(delta)
    if d is None:
        return
    stats["rational fibres"] += 1
    for h in sorted({d,-d}):
        direction = rb.directions((u*k-v*h,v*k+u*h))
        assert direction!=(0,0)
        for Z,s in rb.fourth_roots(direction,stats,"S"):
            K = s*s
            if u*Z[0]+v*Z[1]!=k*K:
                continue
            Wdir = rb.directions(rb.star(rb.mul(Z,F)))
            for W,t in rb.fourth_roots(Wdir,stats,"T"):
                a,b,c,d = (x[1] for x in words(C,Z,K,W))
                assert c==a+b and d==a-b
                p,q,r = map(rb.norm,(P,Q,R))
                m = (p*q*r*s*t)**2
                grid = (m+a,m-c,m+b,m-d,m,m+d,m-b,m+c,m-a)
                roots = tuple(rb.integer_root(n) for n in grid)
                assert all(x is not None for x in roots)
                assert all(sum(grid[i] for i in line)==3*m for line in rb.LINES)
                if min(grid)>0 and len(set(grid))==9:
                    norms = (p,q,r,s,t)
                    target = len(set(norms))==5 and all(isprime(n) for n in norms)
                    if target:
                        assert gcd(*roots)==1
                    print("FULL TARGET" if target else "FULL BOARD",P,Q,R,norms,
                          "S^4",Z,"T^4",W,"entries",grid,"roots",roots,
                          "line sum",3*m,flush=True)
                    raise SystemExit(90)
                stats["degenerate grid"] += 1
                yield Z,W,grid,roots


def real_noncolliding(C,data):
    F,u,v,k,N,delta = data
    if delta<=0 or rb.integer_root(delta) is not None:
        return False

    def tests(t):
        Z = u*k-v*t,v*k+u*t
        W = rb.star(rb.mul(Z,F))
        re,im = zip(*words(C,Z,N,W))
        return re+im+tuple(im[a]+sgn*im[b] for a,b in combinations(range(4),2)
                           for sgn in (-1,1))

    for v0,vm,vp in zip(tests(0),tests(-1),tests(1)):
        if vp==vm and 2*v0+(vp+vm-2*v0)*delta==0:
            return False
    return True


def control():
    P,Q,R,S,T = (3,2),(-9,46),(-9,-46),(3,2),(3,-2)
    C = coeffs(P,Q,R)
    stats = Counter()
    z,w = rb.fourth(S),rb.fourth(T)
    match = next((x for x in recover(P,Q,R,C,section(C),stats) if x[:2]==(z,w)),None)
    assert match and min(match[2])>0 and len(set(match[2]))==3
    print("CONTROL",P,Q,R,S,T,"S^4",z,"T^4",w,"roots",match[3],
          "line sum",sum(match[2][:3]),dict(stats),flush=True)


def construct(p_radius,r_radius):
    for qgen,sgen in product(QGENS,SGENS):
        for Q,S in product((qgen,rb.star(qgen)),(sgen,rb.star(sgen))):
            q,s = map(rb.norm,(Q,S))
            i = root(S,2)
            stats = Counter()
            p_lines = corner_slopes(Q,S),edge_lines(Q,i,s*s)
            Ps = lattice_points(p_lines,p_radius)
            stats["primitive P directions"] = len(Ps)
            first_real = None
            for P,p in prime_points(Ps,(q,s),stats,"prime P"):
                r_lines = (coordinate_lines(Q,p*p),coordinate_lines(rb.star(P),q*q),
                           edge_slopes(P,S))
                Rs = lattice_points(r_lines,r_radius)
                stats["primitive R directions"] += len(Rs)
                for R,r in prime_points(Rs,(p,q,s),stats,"prime R",mod8=True):
                    at_r = leading_at_r(P,Q,R,S)
                    stats['passes leading r conditions'] += at_r
                    C = coeffs(P,Q,R)
                    data = section(C)
                    delta = data[-1]
                    stats["negative discriminant" if delta<0 else "nonnegative discriminant"] += 1
                    if rb.integer_root(delta) is None:
                        if not first_real and real_noncolliding(C,data):
                            first_real = P,Q,R,S
                            certs = [l for l in (3,7,11,19,23,31,43)
                                     if pow(delta%l,(l-1)//2,l)==l-1]
                            print("REAL NONCOLLIDING",first_real,"norms",(p,q,r,s),
                                  "at r",at_r,"nonsquare mod",certs,flush=True)
                        continue
                    print("RATIONAL CIRCLE",P,Q,R,S,"norms",(p,q,r,s),flush=True)
                    for z,w,g,roots in recover(P,Q,R,C,data,stats):
                        print("DEGENERATE",P,Q,R,z,w,g,roots,flush=True)
            print("CONSTRUCT",Q,S,(p_radius,r_radius),dict(stats),flush=True)


def matches(A,lines):
    return any(dot(A,(a,b))%m==0 for a,b,m in lines)


def edge_norm(P,Q,S):
    M = rb.mul(rb.mul(rb.sq(P),S),rb.star(Q))
    B = rb.sq(M)
    return rb.norm(sub(rb.scale(B,2),rb.star(B)))


def bounded():
    """Exhaust every height for these Q by inverting the two edge bounds."""
    for qgen in QGENS:
        q = rb.norm(qgen)
        smax = 1
        while (smax+1)**3<=243*q**4:
            smax += 1
        for Q in (qgen,rb.star(qgen)):
            stats = Counter()
            for S,s in split_generators(isqrt(smax)):
                if s==q or s>smax or s%8!=1:
                    continue
                stats["oriented S"] += 1
                corners = corner_slopes(Q,S)
                if not corners:
                    continue
                stats["locally admissible S at q"] += 1
                edge = edge_lines(Q,root(S,2),s*s)
                for P,p in split_generators(isqrt(isqrt(3*q*q*s))):
                    if p in (q,s) or p*p>3*q*q*s or s*s>9*p*q or q**4>2*p**3*s:
                        continue
                    stats["bounded P,S pairs"] += 1
                    if not matches(P,corners) or not matches(P,edge):
                        continue
                    stats["P,S pairs passing q and s"] += 1
                    norm = edge_norm(P,Q,S)
                    fs = factorint(norm)
                    print("BOUNDED EDGE NORM",P,Q,S,norm,fs,flush=True)
                    for r,exp in sorted(fs.items()):
                        r = int(r)
                        if exp<2 or r in (p,q,s) or r%8!=1 or p**4>q*r or q**4>p*r:
                            continue
                        for R in prime_generators(r):
                            stats["recovered R"] += 1
                            if not (matches(R,coordinate_lines(Q,p*p)) and
                                    matches(R,coordinate_lines(rb.star(P),q*q)) and
                                    matches(R,edge_slopes(P,S)) and leading_at_r(P,Q,R,S)):
                                continue
                            stats["R passing inverted conditions"] += 1
                            C = coeffs(P,Q,R)
                            data = section(C)
                            for z,w,g,roots in recover(P,Q,R,C,data,stats):
                                print("DEGENERATE",P,Q,R,z,w,g,roots,flush=True)
            print("BOUNDED",Q,"s <=",smax,dict(stats),flush=True)


if __name__=="__main__":
    from sys import argv

    orientations()
    control()
    if len(argv)>1 and argv[1]=="bounded":
        bounded()
    elif len(argv)>1:
        construct(int(argv[1]),int(argv[2]))
