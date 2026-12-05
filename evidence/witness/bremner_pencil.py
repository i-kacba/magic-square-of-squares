"""Maximal genus-one pencil sections through Bremner's 425^2 grid."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, isqrt, lcm
from center_first import affine_add, square_q


M, A0, B0 = 180625, -41496, 138600
FORMS = ((1,0),(0,1),(0,-1),(1,1),(-1,-1),(1,-1),(-1,0),(-1,1))
LABELS = ('A+', 'B+', 'B-', 'S+', 'S-', 'T+', 'A-', 'T-')
VALUES = tuple(M+a*A0+b*B0 for a,b in FORMS)
BOUND = 11


def direction(a,b):
    if a < 0 or a == 0 and b < 0:
        a,b = -a,-b
    divisor = gcd(a,b)
    return a//divisor,b//divisor


def exceptional_directions():
    result = {direction(b,-a) for a,b in FORMS[:6]}
    for i,j in combinations(range(6),2):
        a,b = FORMS[i]
        c,d = FORMS[j]
        result.add(direction(b*VALUES[j]-d*VALUES[i],c*VALUES[i]-a*VALUES[j]))
    return sorted(result)


def geometry():
    directions = exceptional_directions()
    counts = Counter()
    recipes = []
    for d,e in directions:
        coeffs = tuple(a*d+b*e for a,b in FORMS)
        slopes = tuple(Q(k,s) for k,s in zip(coeffs,VALUES))
        counts[len(set(slopes[:6])-{0})] += 1
        for omit in range(6):
            retained = tuple(i for i in range(6) if i != omit)
            branch = {}
            for i in retained:
                if slopes[i]:
                    branch[slopes[i]] = i
            if len(branch) == 3:
                equivalent = set(slopes[i] for i in retained)
                always_bad = [LABELS[i] for i in (6,7) if slopes[i]==0 or slopes[i] in equivalent]
                recipes.append(((d,e),omit,tuple(sorted(branch.values())),tuple(always_bad)))
    print(f'GEOMETRY directions={len(directions)} full_rank_counts={dict(sorted(counts.items()))} genus_one_recipes={len(recipes)}',flush=True)
    return recipes


def signed_swaps():
    return {(a*sa,b*sb) for a,b in ((A0,B0),(B0,A0)) for sa in (1,-1) for sb in (1,-1)}


def integer_grid(a,b):
    raw = ((M+a,M-a-b,M+b),(M-a+b,M,M+a-b),(M-b,M+a+b,M-a))
    roots = [Q(isqrt(v.numerator),isqrt(v.denominator)) for row in raw for v in row if square_q(v)]
    scale = lcm(*(r.denominator for r in roots))
    if any((v*scale**2).denominator>1 for row in raw for v in row):
        scale = lcm(scale,a.denominator,b.denominator)
    grid = tuple(tuple(int(v*scale**2) for v in row) for row in raw)
    assert all(v*scale**2==w for line,row in zip(raw,grid) for v,w in zip(line,row))
    all_lines = (*grid, *zip(*grid), tuple(grid[i][i] for i in range(3)), tuple(grid[i][2-i] for i in range(3)))
    sums = tuple(sum(line) for line in all_lines)
    assert sums==(3*M*scale**2,)*8 and len({v for row in grid for v in row})==9
    roots = tuple(tuple(isqrt(v) if square_q(Q(v)) else None for v in row) for row in grid)
    return scale*425,grid,roots,sums


def recipe_trial(recipe, totals):
    (d,e),omit,indices,blocked = recipe
    if e == 0:
        totals['known_fixed_corner_recipes'] += 1
        return None
    slopes = [a*d+b*e for a,b in (FORMS[i] for i in indices)]
    p,q,r = slopes
    K = p*q*r
    roots = tuple(K*VALUES[i]//k for i,k in zip(indices,slopes))
    a,b = sum(roots),sum(u*v for u,v in combinations(roots,2))
    P = (Q(0),Q(K)*isqrt(VALUES[indices[0]])*isqrt(VALUES[indices[1]])*isqrt(VALUES[indices[2]]))
    assert P[1]**2 == roots[0]*roots[1]*roots[2]
    print(f'RECIPE {(d,e)=} omit={LABELS[omit]} branch={tuple(LABELS[i] for i in indices)} {blocked=}',flush=True)
    double = affine_add(P,P,a,b)
    point = P
    # A nonintegral short-model abscissa certifies infinite order.
    nontorsion = double is not None and (9*double[0]+3*a).denominator > 1
    if not nontorsion:
        point = None
        for index in range(1,9):
            point = affine_add(point,P,a,b)
            if point is None:
                print(f'TORSION order={index}',flush=True)
                totals['torsion_recipes'] += 1
                return None
        point = P
    totals['infinite_recipes'] += 1
    outcomes = Counter()
    best = None
    for n in range(3,BOUND+1,2):
        point = affine_add(point,double,a,b)
        X,Y = point
        t = X/K
        ac,bc = A0+d*t,B0+e*t
        values = tuple(M+u*ac+v*bc for u,v in FORMS)
        assert all(square_q(values[i]) for i in range(6) if i!=omit)
        if abs(ac)+abs(bc)>=M:
            outcomes['outside_positive'] += 1
            continue
        if len(set((Q(M),*values)))!=9:
            outcomes['collision'] += 1
            continue
        if (ac,bc) in signed_swaps():
            outcomes['seed_symmetry'] += 1
            continue
        score = 1+sum(map(square_q,values))
        assert score>=6
        outcomes[score] += 1
        height = max(abs(t.numerator),t.denominator)
        rank = (score,-height)
        if best is None or rank>best[0]:
            best = rank,n,t,ac,bc,recipe
        if score>=7:
            mask = tuple(square_q(values[i]) for i in (omit,6,7))
            print(f'IMPROVEMENT {score=} {n=} {t=} {ac=} {bc=} {height=} {mask=}',flush=True)
            print('GRID',integer_grid(ac,bc),flush=True)
        if score==9:
            print('WITNESS',flush=True)
            raise SystemExit(0)
    totals.update(outcomes)
    print('OUTCOMES',dict(outcomes),flush=True)
    return best


if __name__ == '__main__':
    assert VALUES == (139129,319225,42025,277729,83521,529,222121,360721)
    assert all(square_q(Q(v)) for v in VALUES[:6]) and not any(square_q(Q(v)) for v in VALUES[6:])
    totals = Counter()
    best = max(result for recipe in geometry() if (result:=recipe_trial(recipe,totals)) is not None)
    print('TOTAL',dict(totals))
    print('BEST',best)
    print('GRID',integer_grid(best[3],best[4]))
