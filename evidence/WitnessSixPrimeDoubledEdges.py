"""Search six distinct split primes with both edge directions doubled."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from math import gcd

from sympy import Matrix, factorint, isprime

from WitnessFivePrimeOneStar import ratio, root
from WitnessFivePrimeThreeStars import prime_generators
from WitnessFivePrimeFiveStars import control_prime, phase_lines, power
import WitnessResidualFourBlock as rb

STAR = (0,1,2,2,3,3)
PAIRS = (((2,1,1),(3,1,-1)),((2,0,1),(3,0,1)),
         ((1,0,-1),(3,0,2)),((1,0,1),(2,0,2)))


def relations(rows, signs):
    return tuple(tuple(
        (tuple(row[k]*w[k]-row[j]*w[j] if u!=i else 0 for u,w in enumerate(rows)),
         Fraction(h*signs[k]*row[k]*signs[j]*row[j]))
        for j,k,h in PAIRS[STAR[i]]) for i,row in enumerate(rows))


def canon(e,c):
    return (tuple(-x for x in e),1/c) if next((x for x in e if x),1)<0 else (e,c)


def norm_tests(local):
    tables = []
    tests = []
    for i,rs in enumerate(local):
        (e,c),(f,d) = rs
        pool = {canon(*x) for x in rs}
        for j in range(6):
            g = gcd(e[j],f[j])
            if g:
                a,b = f[j]//g,-e[j]//g
                pool.add(canon(tuple(a*x+b*y for x,y in zip(e,f)),c**a*d**b))
        tables.append(pool)
        tests.extend(((i,),e,c) for e,c in pool if any(e))
    for i,j in ((2,3),(4,5)):
        tests.extend(((i,j),e,c) for e,c in tables[i]&tables[j] if any(e))
    return sorted(tests)


def norm_margin(tests, weights):
    margins = []
    for indices,e,c in tests:
        degree = (4 if len(indices)==1 else 2) if abs(c)==1 else 1
        left = degree*sum(weights[i] for i in indices)
        right = sum(abs(a)*w for a,w in zip(e,weights))
        margins.append(right-left)
    return min(margins)


ROWS = ((0,1,-1,-1),(1,0,-1,1),(1,1,0,1),(1,1,0,-1),(1,-1,1,0),(1,-1,-1,0))
SIGN = (1,1,1,1)
LOCAL = relations(ROWS,SIGN)
CORNER_NORMS = (5,13,17,29,37,41,53,61,73,89)
EDGE_NORMS = (17,41,73,89,97,113)


def mul_all(*xs):
    z = (1,0)
    for x in xs:
        z = rb.mul(z,x)
    return z


def raw_words(blocks):
    return tuple(mul_all(*(power(z,2*row[j]) if row[j] else (rb.norm(z),0)
                           for z,row in zip(blocks,ROWS)))
                 for j in range(4))


def physical(blocks):
    return tuple(rb.mul(z,z)[1] for z in raw_words(blocks))


def errors(a,b,c,d):
    return c-a-b,d-a+b


def board(blocks):
    a,b,c,d = physical(blocks)
    e = 1
    for z in blocks:
        e *= rb.norm(z)
    m = e*e
    grid = (m+a,m-c,m+b,m-d,m,m+d,m-b,m+c,m-a)
    roots = tuple(rb.integer_root(v) for v in grid)
    sums = tuple(sum(grid[i] for i in line) for line in rb.LINES)
    C,D = errors(a,b,c,d)
    assert all(h is not None and h*h==v for h,v in zip(roots,grid))
    assert tuple(v-3*m for v in sums)==(-C,0,C,-D,0,D,0,0)
    return grid,roots,sums,3*m


def component(blocks,i):
    A = blocks[i]
    p = rb.norm(A)
    return p,root(A,2)


def rhs(e,c,ps,m):
    v = c.numerator*pow(c.denominator,-1,m)%m
    for x,k in zip(ps,e):
        if x is not None:
            v = v*pow(x,-k,m)%m
    return v


def local_ok(blocks,i):
    p,ii = component(blocks,i)
    m = p*p
    phases = tuple(None if j==i else pow(ratio(B,ii,m),2,m)
                   for j,B in enumerate(blocks))
    return all(rhs(e,c,phases,m)==1 for e,c in LOCAL[i])


@lru_cache(maxsize=24000)
def diagonal_factors(a,b):
    return frozenset(int(p) for x in (a+b,a-b)
                     for p,k in factorint(abs(x)).items() if k>=2 and p%8==1)


def inverse_right(P,Q,R,S):
    a,b = mul_all(P,Q,power(R,2),power(S,2))
    assert a+b and a-b
    return diagonal_factors(*sorted((abs(a),abs(b))))-set(map(rb.norm,(P,Q,R,S)))


def scan(p_norms):
    totals = Counter()
    for p in p_norms:
        stats = Counter()
        for q,(r,s) in product(CORNER_NORMS,permutations(EDGE_NORMS,2)):
            if len({p,q,r,s})!=4:
                continue
            for P,Q,R,S in product(*(tuple(prime_generators(n)) for n in (p,q,r,s))):
                stats["oriented fixed four"] += 1
                candidates = inverse_right(P,Q,R,S)
                for t,u in permutations(sorted(candidates),2):
                    stats["ordered inverted norm pairs"] += 1
                    for T,U in product(prime_generators(t),prime_generators(u)):
                        blocks = P,Q,R,S,T,U
                        stats["oriented inverted completions"] += 1
                        if not all(local_ok(blocks,i) for i in (4,5)):
                            continue
                        stats["both equations at t,u"] += 1
                        complete = all(local_ok(blocks,i) for i in (2,3))
                        stats["both equations at all four edges"] += complete
                        grid,roots,sums,target = board(blocks)
                        print("EDGE CANDIDATE",blocks,"norms",(p,q,r,s,t,u),
                              "all four edges",complete,"roots",roots,
                              "eight deviations",tuple(v-target for v in sums),flush=True)
                        if min(grid)>0 and len(set(grid))==9 and sums==(target,)*8:
                            print("WITNESS",grid,"roots",roots,"sum",target,flush=True)
                            raise SystemExit(90)
        totals.update(stats)
        print("INVERSION",p,dict(stats),flush=True)
    print("INVERSION TOTAL",dict(totals),flush=True)


def corner_targets(blocks,i):
    p,ii = component(blocks,i)
    m = p*p
    phases = tuple(None if B is None or j==i else pow(ratio(B,ii,m),2,m)
                   for j,B in enumerate(blocks))
    (e,c),(f,d) = LOCAL[i]
    det = e[0]*f[1]-e[1]*f[0]
    assert abs(det)==1
    v,w = rhs(e,c,phases,m),rhs(f,d,phases,m)
    X = pow(v,det*f[1],m)*pow(w,-det*e[1],m)%m
    Y = pow(v,-det*f[0],m)*pow(w,det*e[0],m)%m
    return phase_lines(p,ii,X),phase_lines(p,ii,Y)


def control():
    R,S,T,U = ((4,1),(5,4),(8,3),(8,5))
    edges = R,S,T,U
    local = [corner_targets((None,None,*edges),i) for i in range(2,6)]
    used = tuple(map(rb.norm,edges))
    P = control_prime(tuple(x[0] for x in local),used)
    Q = control_prime(tuple(x[1] for x in local),(*used,rb.norm(P)))
    blocks = P,Q,*edges
    ns = tuple(map(rb.norm,blocks))
    assert len(set(ns))==6 and all(isprime(n) for n in ns)
    assert set(used[2:])<=inverse_right(P,Q,R,S)
    assert all(local_ok(blocks,i) for i in range(2,6))
    grid,roots,sums,target = board(blocks)
    residual = errors(*physical(blocks))
    assert all(all(v%n**2==0 for n in used) and v!=0 for v in residual)
    print("CRT CONTROL",blocks,"norms",ns,"roots",roots,"target sum",target,
          "eight deviations",tuple(v-target for v in sums),"positive",min(grid)>0,
          "distinct",len(set(grid)),flush=True)
    blocks = tuple(power((3,2),k) for k in (1,2,-1,-1,1,-1))
    grid,roots,sums,target = board(blocks)
    assert min(grid)>0 and len(set(grid))==3 and sums==(target,)*8
    print("EXACT CONTROL",blocks,"roots",roots,"eight sums",sums,flush=True)


if __name__=="__main__":
    from sys import argv

    weights = (2,)*6
    tests = norm_tests(LOCAL)
    assert norm_margin(tests,weights)>0
    assert len(set(ROWS))==6 and Matrix(ROWS).rank()==4
    print("PROFILE",ROWS,"signs",SIGN,"norm weights",weights,
          "inequalities",len(tests),"margin",norm_margin(tests,weights),flush=True)
    if argv[1]=="scan":
        scan(tuple(map(int,argv[2:])) or CORNER_NORMS)
    elif argv[1]=="control":
        control()
