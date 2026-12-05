
"""Exact secant sections of the six diagonal magic-square quadrics."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm
from sys import argv

from sympy import Matrix, Poly, QQ, Symbol, groebner, symbols

SHAPES = {
    "same": ((25,17,31,"A+"), (65,47,79,"A+"), (145,119,167,"A+")),
    "mixed": ((25,17,31,"A+"), (65,47,79,"B+"), (145,119,167,"A-")),
    "reverse": ((25,17,31,"A+"), (145,119,167,"B-"), (257,223,287,"B+")),
    "space": ((25,17,31,"A+"), (65,47,79,"B+"), (145,119,167,"A-"), (257,223,287,"B-")),
}
LINES = ((0,1,2), (3,4,5), (6,7,8), (0,3,6), (1,4,7), (2,5,8), (0,4,8), (2,4,6))
P = 65521
t = Symbol("t")


def forms(z):
    a,b,c,d,e,f,g,h,i = z
    return (b+a+c-3*e, d+a-c-e, f-a+c-e, g+c-2*e, h-a-c+e, i+a-2*e)


def base(spec):
    e,lo,hi,axis = spec
    assert 0 < lo < e < hi and lo*lo+hi*hi == 2*e*e
    if axis[1] == "-":
        lo,hi = hi,lo
    r = (hi,lo,e,lo,e,hi,e,hi,lo) if axis[0] == "A" else (e,lo,hi,hi,e,lo,lo,hi,e)
    assert not any(forms(tuple(x*x for x in r)))
    return r


def bit(i):
    return 0 if i == 4 else 1 << (i if i < 4 else i-1)


def signed(r,mask):
    return tuple(-x if mask & bit(i) else x for i,x in enumerate(r))


def polar(u,v):
    return forms(tuple(a*b for a,b in zip(u,v)))


def modular_rank(cols):
    pivots = {}
    for c in cols:
        col = [v % P for v in c]
        for j in sorted(pivots):
            if col[j]:
                k = col[j]
                q = pivots[j]
                col = [(v-k*w) % P for v,w in zip(col,q)]
        j = next((i for i,v in enumerate(col) if v),None)
        if j is not None:
            pivots[j] = [v*pow(col[j],-1,P) % P for v in col]
    return len(pivots)


def combine(points, lam):
    return tuple(sum(a*b for a,b in zip(lam,c)) for c in zip(*points))


def sample(stats,key,*args):
    stats[key] += 1
    if stats[key] == 1:
        print("EXAMPLE",key,*args,flush=True)


def check(points,lam,stats,meta):
    roots = combine(points,lam)
    assert all(lam) and not any(forms(tuple(a*a for a in roots)))
    if not all(roots) or len({a*a for a in roots}) != 9:
        sample(stats,"isolated collision",meta,"lambda",lam,"roots",roots)
        return
    den = lcm(*(Q(r).denominator for r in roots))
    ints = tuple(int(den*r) for r in roots)
    common = gcd(*ints)
    vals = tuple((r//common)**2 for r in ints)
    sums = tuple(sum(vals[i] for i in row) for row in LINES)
    assert vals[4] > 0 and min(vals)>0 and len(set(vals))==9 and sums == (3*vals[4],)*8
    print("FULL",meta,"lambda",lam,"primitive grid",vals,"sums",sums,flush=True)
    raise SystemExit(90)


def forbidden(roots):
    return roots+tuple(r+s for r,s in combinations(roots,2))+tuple(r-s for r,s in combinations(roots,2))


def family(points, polynomial_lam, stats, meta):
    # Kronecker substitutions (1,t,t³,t⁹) are injective on homogeneous
    # polynomials of degree at most two before this substitution.
    roots = combine(points,polynomial_lam)
    polynomials = tuple(Poly(r,t,domain=QQ) for r in (*polynomial_lam,*forbidden(roots)))
    if any(f.is_zero for f in polynomials):
        sample(stats,"family forced collision or zero support",meta)
        return
    bound = sum(f.degree() for f in polynomials)
    for k in range(bound+1):
        if all(f.eval(k) for f in polynomials):
            check(points,tuple(Poly(f,t).eval(k) for f in polynomial_lam),stats,meta)
    raise AssertionError("nonzero product has too many roots")


def reconstruct(z,n):
    if n==3:
        a,b,c = z
        return (a*b,a*c,b*c)
    a,b,c,d,e,f = z
    return (a*b,a*d,b*d,b*e)


def consistency(z):
    a,b,c,d,e,f = z
    return (a*f-b*e,a*f-c*d)


def from_solutions(points,z,n,stats,meta):
    if not all(z):
        stats["zero product vector coordinate"] += 1
        return
    if n==4 and any(consistency(z)):
        stats["incompatible products"] += 1
        return
    check(points,reconstruct(z,n),stats,meta)


def zero_dimensional(polys, variables):
    if not variables:
        if not any(polys):
            yield ()
        return
    basis = groebner(polys,*variables,domain=QQ,order="lex")
    if list(basis)==[1]:
        return
    assert basis.is_zero_dimensional
    x = variables[-1]
    equation = next(f for f in basis if f.free_symbols <= {x})
    for r in Poly(equation,x,domain=QQ).ground_roots():
        residual = [f.subs(x,r) for f in basis]
        for rest in zero_dimensional(residual,variables[:-1]):
            yield (*rest,r)


def sparse_section(points, cols, stats, meta):
    # Affine chart lambda[0]=1, saturated by the other lambdas.
    p,q,r,w = symbols("p q r w")
    lam = (1,p,q,r)
    terms = [a*b for a,b in combinations(lam,2)]
    equations = [sum(a*b for a,b in zip(row,terms)) for row in zip(*cols)]
    basis = groebner(equations+[w*p*q*r-1],w,p,q,r,domain=QQ,order="lex")
    if list(basis)==[1]:
        stats["empty saturated chart"] += 1
        return
    if basis.is_zero_dimensional:
        solutions = list(zero_dimensional(list(basis),(w,p,q,r)))
        stats["rational isolated roots"] += len(solutions)
        for _,*rr in solutions:
            check(points,(1,*rr),stats,meta)
        return
    # Remove each forbidden linear hyperplane exactly before deciding dimension.
    equations = [f for f in basis if w not in f.free_symbols]
    for f in forbidden(combine(points,lam)):
        if not f:
            stats["saturated collision"] += 1
            return
        if not getattr(f,"free_symbols",set()):
            continue
        quotient = groebner(equations+[w*f-1],w,p,q,r,domain=QQ,order="lex")
        if list(quotient)==[1]:
            stats["saturated collision"] += 1
            return
        equations = [g for g in quotient if w not in g.free_symbols]
    locus = groebner(equations,p,q,r,domain=QQ,order="lex")
    if locus.is_zero_dimensional:
        for answer in zero_dimensional(equations,(p,q,r)):
            if all(answer):
                check(points,(1,*answer),stats,meta)
        return
    print("OPEN",meta,"equations",equations,flush=True)
    stats["open positive dimension"] += 1


def section(points, cols, stats, meta):
    n = len(points)
    if n == 2:
        if any(cols[0]):
            stats["proper secant"] += 1
        else:
            stats["contained line"] += 1
            family(points,(1,t),stats,meta)
        return
    if modular_rank(cols) == len(cols):
        stats["rank "+str(len(cols))] += 1
        return
    kernel = Matrix(cols).T.nullspace()
    stats["rank "+str(len(cols)-len(kernel))] += 1
    if not kernel:
        return
    if modular_rank(points)<n and Matrix(points).rank()<n:
        stats["dependent seeds"] += 1
        return
    k = len(kernel)
    if k==1:
        from_solutions(points,kernel[0],n,stats,meta)
        return
    if n==3:
        z = sum((v*t**(3**i) for i,v in enumerate(kernel)),Matrix.zeros(3,1))
        family(points,reconstruct(z,n),stats,meta)
        return
    if k==2:
        z = kernel[0]+t*kernel[1]
        conditions = [Poly(f,t,domain=QQ) for f in consistency(z)]
        if all(f.is_zero for f in conditions):
            family(points,reconstruct(z,n),stats,meta)
            return
        g = conditions[0].gcd(conditions[1])
        for r in g.ground_roots():
            from_solutions(points,z.subs(t,r),n,stats,meta)
        if not any(consistency(kernel[1])):
            from_solutions(points,kernel[1],n,stats,meta)
        return
    sparse_section(points,cols,stats,meta)


def scan(name, support, start, stop):
    specs = SHAPES[name]
    allowed = tuple(range(256)) if len(specs)==3 else tuple(i for i in range(256) if i.bit_count()<=2)
    if support == len(specs):
        template = tuple(range(len(specs)))
    else:
        template = tuple(int(i) for i in start)
    r = [base(specs[i]) for i in template]
    pqs = tuple(combinations(range(len(r)),2))
    tables = [tuple(polar(r[i],signed(r[j],m)) for m in range(256)) for i,j in pqs]
    collisions = tuple((i,j) for i,j in combinations(range(9),2) if all(v[i]==v[j] for v in r))
    stats = Counter()
    seen = set()
    domains = [(0,) if i==0 else allowed for i in template]
    if support == len(specs):
        domains[1] = allowed[int(start):int(stop)]
    for masks in product(*domains):
        rel = tuple(i^masks[0] for i in masks)
        if rel in seen:
            continue
        seen.add(rel)
        stats["tuples"] += 1
        meta = (name,template,rel)
        if any(all(bool(m & bit(i))==bool(m & bit(j)) for m in rel) for i,j in collisions):
            stats["ambient collision"] += 1
            continue
        cols = tuple(tab[rel[i]^rel[j]] for (i,j),tab in zip(pqs,tables))
        points = tuple(signed(x,m) for x,m in zip(r,rel))
        section(points,cols,stats,meta)
    print("FINAL",name,support,start,stop,sorted(stats.items()),flush=True)


def proportional(u,v,indices):
    i,*rest = indices
    return all(u[j]*v[i]==v[j]*u[i] for j in rest)


def rectangles(start,stop,sizes=(2,3,4)):
    u,v = map(base,SHAPES["space"][:2])
    others = tuple(i for i in range(9) if i!=4)
    masks = [(sum(bit(i) for i in indices),indices) for size in sizes
             for indices in combinations(others,size)]
    coord = tuple(forms(tuple(int(i==j) for i in range(9))) for j in range(9))
    spaces = []
    for mask,indices in masks:
        fixed = tuple(coord[i] for i in indices)
        off = tuple(i for i in range(9) if i not in indices)
        complement = tuple(coord[i] for i in off)
        spaces.append((mask,indices,off,fixed,Matrix(fixed).rank(),
                       complement,Matrix(complement).rank()))
    stats = Counter()
    for m in range(start,stop):
        w = signed(v,m)
        uv = polar(u,w)
        for mask,indices,off,fixed,rank,complement,off_rank in spaces:
            stats["configurations"] += 1
            if proportional(u,w,indices) or proportional(u,w,off):
                stats["dependent seeds"] += 1
                continue
            points = (u,signed(u,mask),w,signed(w,mask))
            meta = ("rect",m,mask)
            cols = tuple(polar(a,b) for a,b in combinations(points,2))
            if modular_rank(fixed+(uv,))>rank or Matrix(fixed+(uv,)).rank()>rank:
                if not stats["rank-drop collision by complement"]:
                    print("EXAMPLE rank-drop",meta,points,"polar rank",Matrix(cols).rank(),flush=True)
                stats["rank-drop collision by complement"] += 1
                continue
            # Now use the restriction to J. If it has at least four cells,
            # a single source on J again forces a repeated square.
            if len(indices)>=4 and (modular_rank(complement+(uv,))>off_rank or
                                    Matrix(complement+(uv,)).rank()>off_rank):
                stats["rank-drop collision by switched block"] += 1
                continue
            stats["polar in both tested spans"] += 1
            section(points,cols,stats,meta)
    print("FINAL rectangles",start,stop,sorted(stats.items()),"switch sizes",sizes,flush=True)


def controls():
    u,v = map(base,SHAPES["space"][:2])
    mask = bit(0)+bit(1)
    points = (u,signed(u,mask),v,signed(v,mask))
    assert Matrix(points).rank()==4
    g,d = Matrix([[u[0],v[0]],[u[1],v[1]]]).inv()*Matrix([v[0],-v[1]])
    coefficients = (g/2,-g/2,(1+d)/2,(1-d)/2)
    result = combine(points,coefficients)
    assert all(coefficients) and tuple(a*a for a in result)==tuple(a*a for a in v)
    print("RECTANGLE CONTROL",points,"lambda",coefficients,"roots",result,
          "polar rank",Matrix([polar(a,b) for a,b in combinations(points,2)]).rank(),flush=True)
    three = tuple(map(base,SHAPES["same"]))
    target = base((257,223,287,"A+"))
    matrix = Matrix(three).T
    lam = tuple(matrix.gauss_jordan_solve(Matrix(target))[0])
    assert all(lam) and combine(three,lam)==target
    print("CONIC CONTROL",three,"lambda",lam,"new roots",target,
          "polar rank",Matrix([polar(a,b) for a,b in combinations(three,2)]).rank(),flush=True)


if __name__ == "__main__":
    if argv[1] in ("rect","rect5"):
        sizes = (2,3,4) if argv[1] == "rect" else (5,)
        rectangles(int(argv[2]),int(argv[3]),sizes)
    elif argv[1] == "control":
        controls()
    elif argv[2] == "lower":
        n = len(SHAPES[argv[1]])
        size = int(argv[3])
        assert 2 <= size < n
        for indices in combinations(range(n),size):
            scan(argv[1],size,"".join(map(str,indices)),0)
    else:
        scan(argv[1],int(argv[2]),argv[3],argv[4])
