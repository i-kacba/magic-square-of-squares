
"""One-star rank-four switching classes and two full-row recovery."""
from collections import Counter
from itertools import combinations, islice, product
from math import gcd, lcm

import FourPrimeSquarefreeCensus as census
import WitnessResidualFourBlock as rb

PERMS=((0,1,2,3),(1,0,2,3),(0,1,3,2),(1,0,3,2))
SIGNS=tuple((1,*s) for s in product((1,-1),repeat=3))


def audit_stars(n):
    columns=census.columns
    seeds=[]
    classifications=Counter()
    for c in combinations(range(len(columns)),4):
        if sum(columns[j].count(0) for j in c)!=n:
            continue
        if not census.determinant(c):
            classifications["rank deficient"]+=6
            continue
        for a,b in combinations(c,2):
            edge=tuple(i for i in c if i not in (a,b))
            sig=(a,b,*edge)
            reason,_=census.classify(sig)
            classifications[reason]+=1
            if reason=="accepted":
                seeds.append(sig)
    transforms=list(census.generators())
    seen=set()
    out=[]
    for s in seeds:
        if s in seen:
            continue
        orbit=census.orbit(s,transforms)
        assert not orbit&seen and len(orbit)<=len(seeds)
        assert all(census.determinant(t) and census.classify(t)[0]=="accepted" for t in orbit)
        seen.update(orbit)
        out.append((min(orbit),len(orbit)))
    assert len(seen)==len(seeds)
    return classifications,sorted(out)


def roles(signature):
    cols=[census.columns[j] for j in signature]
    rows=list(zip(*cols))
    a,=tuple(i for i,r in enumerate(rows) if 0 in r)
    full=tuple(i for i,r in enumerate(rows) if 0 not in r)
    for i,b in enumerate(full):
        c,d=tuple(k for k in full if k!=b)
        yield i,tuple(tuple(col[k] for k in (a,b,c,d)) for col in cols)


def plan():
    counts,classes=audit_stars(1)
    edge_orbits=sum(any(census.stars[j] for j in s[2:]) for s,_ in classes)
    print("CENSUS",dict(counts),"orbits",len(classes),"edge-star orbits",edge_orbits,flush=True)
    for i,(s,n) in enumerate(classes):
        print("ORBIT",i,s,n,"det",abs(census.determinant(s)),"roles",list(roles(s)),flush=True)
    return classes

FIXED_A=((9,4),(8,7),(11,4),(12,7))


def fixed_b():
    return tuple(z for z in rb.block_box(2,16,False)
                 if rb.norm(z)>61 and len(rb.factors(rb.norm(z)))==1)


def high_pool(start, size):
    def eligible():
        for x,y in product(range(start,start+16),range(1,33)):
            n=rb.norm((x,y))
            if (x+y)%2 and gcd(x,y)==1 and rb.factors(n)==(n,):
                yield x,y
    blocks=tuple(islice(eligible(),size))
    assert len(blocks)==size
    return blocks


def flip(z,sign):
    return z if sign==1 else rb.star(z)


def part(a,A,k):
    return (rb.norm(a)**2,0) if not k else flip(A,k)


def setup(a,b,cols):
    A,B=rb.fourth(a),rb.fourth(b)
    C=[]
    V=[]
    signs=[]
    for i,j,k,l in cols:
        # Conjugate the column if the fourth sign is negative.
        left=rb.mul(part(a,A,i*l),part(b,B,j*l))
        zsign=k*l
        C.append(left)
        V.append((-zsign*left[1],zsign*left[0]))
        signs.append(zsign)
    return tuple(C),tuple(V),tuple(signs)


def stripped(C,sz,Z):
    return tuple(rb.mul(w,flip(Z,s)) for w,s in zip(C,sz))


def swap_full(cols):
    return tuple((*r[:2],r[3],r[2]) for r in cols)


def validate_grid(norms,words,W,perm,sig,meta):
    a,b,c,d=tuple(k*rb.mul(words[j],W)[1] for j,k in zip(perm,sig))
    assert a+b==c and a-b==d
    e=1
    for n in norms:
        e*=n
    m=e*e
    g=(m+a,m-a-b,m+b,m-a+b,m,m+a-b,m-b,m+a+b,m-a)
    assert all(rb.integer_root(v) is not None for v in g)
    assert all(sum(g[i] for i in line)==3*m for line in rb.LINES)
    if min(g)>0 and len(set(g))==9:
        print("FULL",meta,"centre root",e,"grid",g,flush=True)
        raise SystemExit(90)
    return g


def squarefree_norm(n):
    from sympy import factorint
    return all(e==1 for e in factorint(n).values())


def search(start,stop,high=False):
    classes=audit_stars(1)[1]
    stats=Counter()
    examples=set()
    As=high_pool(10000,4) if high else FIXED_A
    Bs=high_pool(11000,8) if high else fixed_b()
    print("BATCH",start,stop,"A",As[start:stop],"B",Bs,flush=True)
    for a0,b0 in product(As[start:stop],Bs):
        m,n=rb.norm(a0),rb.norm(b0)
        assert rb.factors(m)==(m,) and rb.factors(n)==(n,)
        if high:
            assert m*n>10**15
        if gcd(m,n)!=1:
            continue
        stats["norm pairs"]+=1
        for sa,sb in product((1,-1),repeat=2):
            a,b=flip(a0,sa),flip(b0,sb)
            cache={}
            for index,(signature,_) in enumerate(classes):
                for role,cols in roles(signature):
                    lefts=[setup(a,b,cols),setup(a,b,swap_full(cols))]
                    for perm,sig in product(PERMS,SIGNS):
                        stats["cases"]+=1
                        C,V,sz=lefts[0]
                        f=rb.quadratic(C,V,perm,sig)
                        roots=rb.rational_directions(*f)
                        rev=False
                        if roots is None:
                            stats["identity in third"]+=1
                            C,V,sz=lefts[1]
                            rev=True
                            f=rb.quadratic(C,V,perm,sig)
                            roots=rb.rational_directions(*f)
                        if roots is None:
                            stats["identity in both"]+=1
                            if "identity" not in examples:
                                examples.add("identity")
                                print("IDENTITY",a,b,index,role,perm,sig,flush=True)
                            continue
                        if not roots:
                            stats["no rational direction"]+=1
                            A,B,C0=f
                            assert A
                            discriminant=B*B-4*A*C0
                            key="negative discriminant" if discriminant<0 else "positive nonsquare discriminant"
                            stats[key]+=1
                            continue
                        stats["split or tangent"]+=1
                        for D in roots:
                            stats["direction occurrences"]+=1
                            if D not in cache:
                                cache[D]=rb.fourth_roots(D,stats,"unique third")
                            for Z,r in cache[D]:
                                stats["nontrivial third fourth"]+=1
                                if gcd(r,m*n)!=1 or not squarefree_norm(r):
                                    stats["third fails admissibility"]+=1
                                    continue
                                stats["eligible third"]+=1
                                words=stripped(C,sz,Z)
                                f0,f1=rb.signed_errors(words,perm,sig)
                                assert f0[0]%2 and f1[0]%2 and rb.area(f0,f1)==0
                                horizon=rb.directions(rb.star(f0))
                                meta=(a,b,index,role,perm,sig,rev)
                                print("SINGULAR",meta,"C^4",Z,"N(C)",r,"D direction",horizon,flush=True)
                                for W,s in rb.fourth_roots(horizon,stats,"fourth"):
                                    if gcd(s,m*n*r)!=1 or not squarefree_norm(s):
                                        stats["fourth fails admissibility"]+=1
                                        continue
                                    stats["eligible fourth"]+=1
                                    g=validate_grid((m,n,r,s),words,W,perm,sig,meta)
                                    print("DEGENERATE",meta,Z,W,g,flush=True)
    print("FINAL",start,stop,dict(stats),flush=True)


def modular_sample():
    classes=audit_stars(1)[1]
    a,b=FIXED_A[0],(8,3)
    for p in (7,11,19,23,31,43,47,59,67,71,79,83,103,127):
        directions=set()
        for x,y in [(t,1) for t in range(p)]+[(1,0)]:
            r,s=rb.fourth((x,y))
            r,s=r%p,s%p
            assert r or s
            if s:
                directions.add((r*pow(s,-1,p)%p,1))
            else:
                directions.add((1,0))
        for index,(signature,_) in enumerate(classes):
            for role,cols in roles(signature):
                C,_,sz=setup(a,b,cols)
                if all(rb.area(*rb.signed_errors(stripped(C,sz,Z),perm,sig))%p
                       for Z,perm,sig in product(directions,PERMS,SIGNS)):
                    print("MODULAR",p,index,role,"A,B",a,b,"digits",cols,
                          "fourth directions",sorted(directions),flush=True)
                    return
    print("NO MODULAR SAMPLE",flush=True)


def z_power(z,n):
    if n<0:
        return z_power(rb.star(z),-n)
    g=(1,0)
    for _ in range(n):
        g=rb.mul(g,z)
    return g


def control():
    from sympy import Matrix
    from fractions import Fraction
    classes=audit_stars(1)[1]
    for index,(signature,_) in enumerate(classes):
        for role,cols in roles(signature):
            M=Matrix(cols)
            inverse=M.inv()
            for target in ((0,1,1,-1),(1,0,1,1)):
                for sig in SIGNS:
                    branch=inverse*Matrix([x*y*col[3] for x,y,col in zip(target,sig,cols)])
                    den=lcm(*(Fraction(t).denominator for t in branch))
                    ns=tuple(int(x*den) for x in branch)
                    if not all(ns) or max(map(abs,ns))>4:
                        continue
                    a,b,c,d=(z_power((2,1),n) for n in ns)
                    C,V,sz=setup(a,b,cols)
                    Z,W=rb.fourth(c),rb.fourth(d)
                    p=PERMS[0]
                    coeff=rb.quadratic(C,V,p,sig)
                    roots=rb.rational_directions(*coeff)
                    if roots is None:
                        continue
                    assert rb.directions(Z) in roots
                    f,h=rb.signed_errors(stripped(C,sz,Z),p,sig)
                    direction=rb.directions(rb.star(f))
                    assert (Z,rb.norm(c)) in rb.fourth_roots(rb.directions(Z),Counter(),"third")
                    assert (W,rb.norm(d)) in rb.fourth_roots(direction,Counter(),"fourth")
                    norms=tuple(map(rb.norm,(a,b,c,d)))
                    grid=validate_grid(norms,stripped(C,sz,Z),W,p,sig,"control")
                    assert min(grid)>0 and 1<len(set(grid))<9
                    print("CONTROL",index,role,cols,"exponents",ns,"signs",sig,
                          "blocks",(a,b,c,d),"quadratic",coeff,"directions",roots,
                          "W direction",direction,"powers",Z,W,"grid",grid,flush=True)
                    return
    raise AssertionError("no control")
if __name__=="__main__":
    from sys import argv
    if len(argv)==1:
        plan()
    elif argv[1]=="modular":
        modular_sample()
    elif argv[1]=="control":
        control()
    elif argv[1]=="high":
        search(*map(int,argv[2:]),high=True)
    else:
        search(*map(int,argv[1:]))
