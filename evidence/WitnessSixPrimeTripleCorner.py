"""Invert a shared-corner modulus and reconstruct the last Gaussian block."""

from collections import Counter
from itertools import permutations, product

from sympy import Matrix, factorint, isprime

from WitnessFivePrimeOneStar import ratio, root
from WitnessFivePrimeThreeStars import prime_generators
from WitnessFivePrimeFiveStars import control_prime, phase_lines, power
from WitnessSixPrimeDoubledEdges import canon, mul_all, norm_margin
import WitnessResidualFourBlock as rb

ROWS = ((0,1,1,1),(0,1,1,-1),(0,1,-1,1),
        (1,0,1,-1),(1,1,0,1),(1,-1,-1,0))
SIGN = (1,1,1,1)
STARS = (0,0,0,1,2,3)
PAIRS = (((2,1,1),(3,1,-1)),((2,0,1),(3,0,1)),
         ((1,0,-1),(3,0,2)),((1,0,1),(2,0,2)))
CORNER_NORMS = (5,13,17,29,37,41,53,61,73,89,97,101,109,113)
EDGE_NORMS = (17,41,73,89,97,113,137,193,233,241,257,281)
CTRL = (3,-1,3,2,-4,2)


def relations():
    from fractions import Fraction

    return tuple(tuple(
        (tuple(row[k]*w[k]-row[j]*w[j] if u!=i else 0 for u,w in enumerate(ROWS)),
         Fraction(h*SIGN[k]*row[k]*SIGN[j]*row[j]))
        for j,k,h in PAIRS[STARS[i]]) for i,row in enumerate(ROWS))


LOCAL = relations()


def inequalities():
    from math import gcd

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
    for i,j in ((0,1),(0,2),(1,2)):
        tests.extend(((i,j),e,c) for e,c in tables[i]&tables[j] if any(e))
    return sorted(tests)


def raw_words(blocks):
    return tuple(mul_all(*(power(z,2*row[j]) if row[j] else (rb.norm(z),0)
                           for z,row in zip(blocks,ROWS)))
                 for j in range(4))


def physical(blocks):
    return tuple(rb.mul(z,z)[1] for z in raw_words(blocks))


def errors(a,b,c,d):
    return c-a-b,d-a+b


def board(v,n):
    a,b,c,d = v
    m = n*n
    grid = (m+a,m-c,m+b,m-d,m,m+d,m-b,m+c,m-a)
    roots = tuple(rb.integer_root(v) for v in grid)
    sums = tuple(sum(grid[i] for i in line) for line in rb.LINES)
    e,f = errors(a,b,c,d)
    assert all(x is not None and x*x==v for x,v in zip(roots,grid))
    assert tuple(v-3*m for v in sums)==(-e,0,e,-f,0,f,0,0)
    return grid,roots,sums,3*m


def inversions(P,Q,R,T,U):
    A,B,C,D = (rb.mul(w,w) for w in raw_words((P,Q,R,(1,0),T,U)))
    H = (C[0]-2*A[0]-D[0],C[1]-2*A[1]+D[1])
    return (A,B,C,D),H


def recovery(P,Q,R,T,U,stats,*,control=False):
    from math import prod

    A,H = inversions(P,Q,R,T,U)
    if H==(0,0):
        stats["zero linear direction forces b=0"] += 1
        return
    a,b,c,d = A
    fixed = tuple(map(rb.norm,(P,Q,R,T,U)))
    for Z,s in rb.fourth_roots(rb.directions(rb.star(H)),stats,"S"):
        if not control and (s in fixed or not isprime(s)):
            continue
        stats["recovered S"] += 1
        v = tuple(w[1] for w in (rb.mul(a,Z),rb.scale(b,s*s),
                                 rb.mul(c,Z),rb.mul(d,rb.star(Z))))
        g,h = errors(*v)
        assert g+h==0
        grid,roots,sums,target = board(v,prod(fixed)*s)
        fits = sums==(target,)*8
        print("EXACT RECOVERY",P,Q,R,T,U,"S^4",Z,"s",s,"roots",roots,
              "eight deviations",tuple(v-target for v in sums),
              "positive",min(grid)>0,"distinct",len(set(grid)),flush=True)
        if fits and min(grid)>0 and len(set(grid))==9:
            print("WITNESS",grid,"roots",roots,"sum",target,flush=True)
            raise SystemExit(90)
        if fits:
            stats["aligned degenerate board"] += 1
            yield Z,grid,roots,target


def square_factors(z,excluded):
    assert all(z)
    return {int(p) for x in z for p,k in factorint(abs(x)).items()
            if k>=2 and p%4==1 and p not in excluded}


def scan(p_norms):
    totals = Counter()
    for p in p_norms:
        stats = Counter()
        for t,u in permutations(EDGE_NORMS,2):
            if p in (t,u):
                continue
            for P,T,U in product(*(tuple(prime_generators(n)) for n in (p,t,u))):
                stats["oriented fixed triple"] += 1
                H = mul_all(power(P,2),T,rb.star(U))
                candidates = square_factors(H,(p,t,u))
                for q,r in permutations(sorted(candidates),2):
                    stats["ordered inverted pairs"] += 1
                    for Q,R in product(prime_generators(q),prime_generators(r)):
                        stats["oriented inverted pairs"] += 1
                        list(recovery(P,Q,R,T,U,stats))
        totals.update(stats)
        print("INVERSION",p,dict(stats),flush=True)
    print("INVERSION TOTAL",dict(totals),flush=True)


def control():
    from math import prod

    P,Q,R = ((2,1),(3,2),(4,1))
    centres = P,Q,R
    used = tuple(map(rb.norm,centres))
    S_lines,T_lines,U_lines = [],[],[]
    for i,C in enumerate(centres):
        n = used[i]
        ii,m = root(C,2),n*n
        X,Y,Z = tuple(1 if i==j else pow(ratio(A,ii,m),2,m)
                        for j,A in enumerate(centres))
        V = -pow(Y,-2,m) if i!=1 else Z**2*pow(X,-2,m)
        W = -pow(Y*Z,-2,m) if i==0 else pow(X,-2,m)
        S_lines.append(phase_lines(n,ii,V%m))
        T_lines.append(phase_lines(n,ii,W%m))
        U_lines.append(phase_lines(n,ii,1))
    S = control_prime(S_lines,used)
    one_mod_eight = ((1,0,4),(0,1,4))
    T = control_prime((*T_lines,one_mod_eight),(*used,rb.norm(S)))
    U = control_prime((*U_lines,one_mod_eight),(*used,rb.norm(S),rb.norm(T)))
    blocks = (*centres,S,T,U)
    ns = tuple(map(rb.norm,blocks))
    assert len(set(ns))==6 and all(isprime(n) for n in ns)
    assert ns[4]%8==ns[5]%8==1
    assert set(used[1:])<=square_factors(mul_all(power(P,2),T,rb.star(U)),
                                        (used[0],ns[4],ns[5]))
    v = physical(blocks)
    es = errors(*v)
    assert all(e%(prod(used)**2)==0 and e!=0 for e in es)
    grid,roots,sums,target = board(v,prod(ns))
    print("CRT CONTROL",blocks,"norms",ns,"roots",roots,"target sum",target,
          "eight deviations",tuple(v-target for v in sums),"positive",min(grid)>0,
          "distinct",len(set(grid)),flush=True)
    list(recovery(P,Q,R,T,U,Counter()))

    P,Q,R,S,T,U = blocks = tuple(power((3,2),e) for e in CTRL)
    got = list(recovery(P,Q,R,T,U,Counter(),control=True))
    assert any(z==rb.fourth(S) and len(set(g))==3 for z,g,_,_ in got)
    print("EXACT CONTROL",blocks,"all eight sums",got[0][3],flush=True)


if __name__=="__main__":
    from sys import argv

    tests = inequalities()
    assert len(set(ROWS))==6 and Matrix(ROWS).rank()==4
    if argv[1]=="profile":
        weights = (2,2,2,2,3,3)
        margin = norm_margin(tests,weights)
        assert margin>0
        print("PROFILE",ROWS,"signs",SIGN,"weights",weights,"tests",len(tests),
              "margin",margin,flush=True)
        print("LOCAL EQUATIONS",LOCAL,flush=True)
    elif argv[1]=="scan":
        scan(tuple(map(int,argv[2:])) or CORNER_NORMS)
    elif argv[1]=="control":
        control()
