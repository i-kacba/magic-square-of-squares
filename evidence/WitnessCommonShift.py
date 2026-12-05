
"""Exact elliptic projections of common translations of magic boards."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt

from cypari2 import Pari
from sympy import factorint

SEEDS = {
    # WitnessBremnerPencil.md
    "Bremner": (139129, 83521, 319225, 360721, 180625, 529, 42025, 277729, 222121),
    # WitnessQuadraticMap.lean
    "Quadratic": (82369, 78481, 156025, 179281, 105625, 31969, 55225, 132769, 128881),
    # WitnessSlopePairs.md, written using its M,A,B.
    "SlopePair": (5769604, 19600, 3600202, 960400, 3129802, 5299204,
                  2659402, 6240004, 490000),
}
LINES = ((0,1,2), (3,4,5), (6,7,8), (0,3,6), (1,4,7), (2,5,8), (0,4,8), (2,4,6))
TRIPLES = tuple(combinations(range(9), 3))
pari = Pari()


def root(value):
    value = Fraction(value)
    if value <= 0:
        return None
    a, b = isqrt(value.numerator), isqrt(value.denominator)
    if a*a == value.numerator and b*b == value.denominator:
        return Fraction(a,b)
    return None


def seed(shape):
    grid = SEEDS[shape]
    assert len(set(grid)) == 9 and min(grid) > 0
    assert all(sum(grid[i] for i in line) == 3*grid[4] for line in LINES)
    return grid


def affine_key(grid):
    values = sorted(grid)
    differences = [n-values[0] for n in values]
    d = gcd(*differences)
    return tuple(n//d for n in differences)


def cubic(cells):
    base, mid, top = sorted(cells)
    u, v = mid-base, top-base
    k = 1
    for p, exp in factorint(gcd(u,v)).items():
        k *= int(p)**(int(exp)//2)
    return base, k*k, u//(k*k), v//(k*k)


def invariant(u,v):
    return Fraction(256*(u*u-u*v+v*v)**3, (u*v*(u-v))**2)


def older_invariants(grid):
    a,b = sorted(abs(grid[i]-grid[4]) for i in (0,2))
    t = sorted((0,a+b,2*a-b))
    return {
        invariant(a,b), invariant(t[1]-t[0], t[2]-t[0]),  # SlopeCurves
        invariant(a*a,b*b),  # RectangleHeight
        invariant(78624**2,99125**2),  # WitnessRectangle
    }


def curve(u,v):
    return pari.ellinit([0,u+v,0,u*v,0])


def rank_census(shape, start, stop):
    grid = seed(shape)
    assert len({affine_key(g) for g in SEEDS.values()}) == len(SEEDS)
    old = older_invariants(grid)
    known = {}
    counts = Counter()
    print("SHAPE",shape,affine_key(grid),"initial squares",
          [i for i in range(9) if root(grid[i])], flush=True)
    for indices in TRIPLES[start:stop]:
        base, scale, u, v = cubic(grid[i] for i in indices)
        if invariant(u,v) in old:
            counts["previous quotient"] += 1
            continue
        model = (u,v)
        if model not in known:
            e = curve(u,v)
            bounds = pari.ellrank(e,0)
            lo,hi = int(bounds[0]),int(bounds[1])
            torsion = None if hi else str(pari.elltors(e))
            known[model] = (lo,hi,torsion,str(bounds[3]))
        lo,hi,torsion,points = known[model]
        if hi==0:
            # Three distinct 2-torsion points are already rational.
            assert torsion.startswith("[4, [2, 2],")
        counts[(lo,hi)] += 1
        print("RANK","".join(map(str,indices)), base,scale,u,v,lo,hi,points,
              "torsion",torsion,flush=True)
    print("FINAL",shape,start,stop,dict(counts), "models",len(known),flush=True)


def check(grid, t):
    cells = tuple(Fraction(c)+t for c in grid)
    if t == 0 or min(cells) <= 0:
        return None
    squares = tuple(i for i, c in enumerate(cells) if root(c))
    assert len(set(cells))==9 and all(sum(cells[i] for i in line)==3*cells[4] for line in LINES)
    if len(squares)==9:
        qs = tuple(root(c) for c in cells)
        common = 1
        for q in qs:
            common = common*q.denominator//gcd(common,q.denominator)
        ints = tuple(int(common*q) for q in qs)
        divisor = gcd(*ints)
        values = tuple((q//divisor)**2 for q in ints)
        assert all(sum(values[i] for i in line)==3*values[4] for line in LINES)
        print("FULL", t, values, flush=True)
        raise SystemExit(90)
    return squares


def kummer(point, u, v):
    if len(point)==1:
        return (Fraction(1),)*3
    x = Fraction(str(point[0]))
    gaps = (0,u,v)
    factors = tuple(x+g for g in gaps)
    return tuple(f if f else product_other(factors,k) for k,f in enumerate(factors))


def product_other(factors, k):
    out = Fraction(1)
    for j,f in enumerate(factors):
        if j != k:
            out *= f
    return out


def parity_vectors(vectors):
    # A finite set of generators is independent modulo torsion if their
    # Kummer classes are independent modulo the image of rational torsion.
    for mask in product((0,1), repeat=len(vectors)):
        if not any(mask):
            continue
        factors = [Fraction(1)]*3
        for use,vector in zip(mask,vectors):
            if use:
                factors = [a*b for a,b in zip(factors,vector)]
        yield mask, tuple(factors)



def rank_rows(shape, part):
    path = f"WitnessCommonShiftRank{shape}{part}.log"
    with open(path) as f:
        lines = f.read().splitlines()
    assert lines[-1].startswith(f"FINAL {shape} {28*part} {28*(part+1)} ")
    for line in lines:
        if not line.startswith("RANK "):
            continue
        _, indices, base, scale, u, v, lo, hi, rest = line.split(maxsplit=8)
        points, torsion = rest.split(" torsion ")
        yield (indices, int(base), int(scale), int(u), int(v), int(lo), int(hi),
               points, torsion)


def cover(shape):
    blocked, seen = [], set()
    counts = Counter()
    for part in range(3):
        for indices,base,scale,u,v,lo,hi,_,torsion in rank_rows(shape,part):
            seen.add((u,v))
            counts[(lo,hi)] += 1
            if hi==0:
                assert torsion.startswith("[4, [2, 2],")
                blocked.append(tuple(map(int,indices)))
    print("COVER",shape,"rank bounds",dict(counts),"distinct models",len(seen),
          "blocked triples",blocked,flush=True)
    for k in (9,8,7,6):
        candidates = [s for s in combinations(range(9),k)
                      if not any(set(b).issubset(s) for b in blocked)]
        print("SIZE",k,"surviving",len(candidates),
              ["".join(map(str,s)) for s in candidates] if k>=7 or len(candidates)<=2 else "",flush=True)


def independent(curve, u, v, candidates):
    torsion = pari.elltors(curve)
    signatures = []
    points = []
    for p in list(torsion[2])+candidates:
        assert pari.ellisoncurve(curve,p)
        vector = kummer(p,u,v)
        if not any(all(root(f) for f in test) for _,test in parity_vectors(signatures+[vector])):
            points.append(p)
            signatures.append(vector)
    # The finite torsion group contributes one Kummer dimension per even
    # cyclic factor. Its image in E(Q)/2E(Q) has trivial odd part.
    known_torsion = sum(int(order)%2==0 for order in torsion[1])
    assert len(points)>=known_torsion
    return points[known_torsion:], signatures


def shifts(e,points,limit):
    multiples = [{n: pari.ellmul(e,p,2*n) for n in range(-limit,limit+1)} for p in points]
    for ns in product(range(-limit,limit+1),repeat=len(points)):
        if next((n for n in ns if n),0) <= 0:
            continue
        acc = pari([0])
        for table,n in zip(multiples,ns):
            acc = pari.elladd(e,acc,table[n])
        assert len(acc)==2 and pari.ellisoncurve(e,acc)
        yield ns,Fraction(str(acc[0]))


def report_shift(grid, t, squares, indices, ns, points):
    values = tuple(Fraction(n)+t for n in grid)
    print("SHIFT",indices,ns,"T",str(t),"squares",squares,"roots",
          tuple(str(root(values[i])) for i in squares),"from",points,flush=True)


def sieve_grid(grid, base, scale, u, v, e, points, limit, examined, counts, indices):
    best = None
    for ns,x in shifts(e,points,limit):
        assert all(root(x+d) for d in (0,u,v))
        t = scale*x-base
        if t in examined:
            counts["repeated"] += 1
            continue
        examined.add(t)
        sq = check(grid,t)
        if sq is not None:
            counts[len(sq)] += 1
            if len(sq)>=4:
                report_shift(grid,t,sq,indices,ns,points)
            if t.denominator>1:
                key = (-len(sq), max(abs(t.numerator),t.denominator), t)
                if best is None or key<best[0]:
                    best = (key,ns,t,sq)
        else:
            counts["zero or nonpositive"] += 1
    return best


def lattice(shape, index_text, limit):
    grid = seed(shape)
    indices = tuple(map(int,index_text))
    assert indices in TRIPLES
    base,scale,u,v = cubic(grid[i] for i in indices)
    assert invariant(u,v) not in older_invariants(grid)
    e = curve(u,v)
    bounds = pari.ellrank(e,1)
    points, signatures = independent(e,u,v,list(bounds[3]))
    assert points
    print("LATTICE", shape,index_text, "base scale u v",base,scale,u,v, "bounds",bounds,
          "generators",points, "Kummer",signatures,"box",limit,flush=True)
    examined, counts = set(), Counter()
    best = sieve_grid(grid,base,scale,u,v,e,points,limit,examined,counts,index_text)
    if best is not None:
        _,ns,t,sq = best
        print("BEST NONINTEGRAL",flush=True)
        report_shift(grid,t,sq,index_text,ns,points)
    print("FINAL",shape,index_text,limit,"total",len(examined),dict(counts),flush=True)


def sweep(shape, part):
    grid = seed(shape)
    examined, counts = set(), Counter()
    for indices,base,scale,u,v,lo,hi,candidates,_ in rank_rows(shape,part):
        if hi==0 or v==2*u:
            continue
        e = curve(u,v)
        points, signatures = independent(e,u,v,list(pari(candidates)))
        if not points:
            counts["no independent points supplied"] += 1
            continue
        # Wide pilot at coefficient bound one. A second slot can enlarge
        # the bound for a chosen projection with an exact rank.
        counts["projections"] += 1
        print("BASIS",indices,"rank",lo,hi,"generators",points,"Kummer",signatures,flush=True)
        sieve_grid(grid,base,scale,u,v,e,points,1,examined,counts,indices)
    print("FINAL SWEEP",shape,part,"distinct shifts",len(examined),dict(counts),flush=True)



def positive_square_quartets():
    grid = seed("Bremner")
    slots = [i for i in range(9) if root(grid[i])]
    old = older_invariants(grid)
    for indices in TRIPLES:
        _,_,u,v = cubic(grid[i] for i in indices)
        old.add(invariant(u,v))
    counts = Counter()
    for indices in combinations(slots,4):
        source = sorted(grid[i] for i in indices)
        base = source[0]
        u,v,w = (n-base for n in source[1:])
        if w==u+v:
            counts["additive rectangle"] += 1
            continue
        d = u*v*w
        intercept,scale,a,b = cubic((u*v,u*w,v*w))
        if invariant(a,b) in old:
            counts["previous invariant"] += 1
            continue
        square_scale = isqrt(scale)
        e = curve(a,b)
        ordinate = Fraction(d,base**2*square_scale**3)
        for c in source:
            ordinate *= root(c)
        point = pari([str((Fraction(d,base)+intercept)/scale),str(ordinate)])
        infinity = pari([str(Fraction(intercept,scale)),str(Fraction(d,square_scale**3))])
        assert all(pari.ellisoncurve(e,p) for p in (point,infinity))
        orders = (int(pari.ellorder(e,point)),int(pari.ellorder(e,infinity)))
        print("QUARTET","".join(map(str,indices)),a,b,"orders",orders,flush=True)
        if 0 in orders:
            counts["positive rank witnessed"] += 1
            continue
        bounds = pari.ellrank(e,0)
        if int(bounds[1]) != 0:
            counts["torsion anchors, positive rank not excluded"] += 1
            continue
        counts["rank zero"] += 1
        torsion = pari.elltors(e)
        generators = list(torsion[2])
        for ns in product(*(range(int(m)) for m in torsion[1])):
            acc = pari([0])
            for n,p in zip(ns,generators):
                acc = pari.elladd(e,acc,pari.ellmul(e,p,n))
            if len(acc)==1:
                continue
            z = Fraction(str(acc[0]))*scale-intercept
            if not z:
                continue
            t = d/z-base
            sq = check(grid,t)
            print("TORSION SHIFT",indices,t,sq,flush=True)
    print("FINAL QUARTETS",dict(counts),flush=True)

if __name__ == "__main__":
    from sys import argv
    if argv[1]=="rank":
        rank_census(argv[2],int(argv[3]),int(argv[4]))
    elif argv[1]=="cover":
        cover(argv[2])
    elif argv[1]=="quartets":
        positive_square_quartets()
    elif argv[1]=="sweep":
        sweep(argv[2],int(argv[3]))
    else:
        lattice(argv[2],argv[3],int(argv[4]))
