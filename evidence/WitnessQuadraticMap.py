
"""Apply one genuine quadratic to five signed roots of a corner proposal."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, lcm
from sys import argv

from WitnessFiveRoot import LINES, rational_offsets, square_root
from WitnessRootRotations import SEEDS

SOURCES = {name: tuple(a for row in seed for a in row) for name, seed in SEEDS.items()}
SOURCES["Sallows"] = (58, 127, 46, 97, 74, 82, 94, 2, 113)
SOURCES["Bremner"] = (373, 289, 565, 425, 23, 205, 527)


def pair_coefficients(a, b):
    """E = g_a²+g_b², D = g_a+g_b for g_a = a²+k*a."""
    return ((a**4+b**4, 2*(a**3+b**3), a*a+b*b), (a*a+b*b, a+b))


def eliminant(a, b, d, e):
    ep, dp = pair_coefficients(a,b)
    eq, dq = pair_coefficients(d,e)
    result = [0]*4
    for i, (p,q) in enumerate(zip(ep,eq)):
        for j, (r,s) in enumerate(zip(dp,dq)):
            result[i+j] += p*s-q*r
    return result


def lift(center, corners, k, stats):
    a,b,d,e = tuple((s-center)*(s-center+k) for s in corners)
    if a+b == 0 or d+e == 0:
        stats["zero shift coefficient"] += 1
        return None
    w = -(a*a+b*b)/(2*(a+b))
    assert 2*w*(d+e)+d*d+e*e == 0 and w
    stats["diagonal solutions"] += 1
    x,xx,y,yy = tuple((1+g/w)**2 for g in (a,b,d,e))
    assert x+xx == y+yy == 2
    grid = (x,3-x-y,y,1-x+y,Q(1),1+x-y,yy,x+y-1,xx)
    assert all(sum(grid[i] for i in line) == 3 for line in LINES)
    u = k-2*center
    v = w-center*center-u*center
    polynomial = tuple(s*s+u*s+v for s in (center,*corners))
    assert tuple((r/w)**2 for r in polynomial) == (Q(1),x,xx,y,yy)
    return grid,u,v


def inspect_grid(name, seed, grid, u, v, stats, boards):
    if min(grid) <= 0:
        stats["nonpositive"] += 1
        return
    if len(set(grid)) != 9:
        stats["repeated"] += 1
        return
    roots = tuple(map(square_root,grid))
    score = sum(r is not None for r in roots)
    stats["positive distinct "+str(score)] += 1
    key = tuple(sorted((abs(grid[0]-1),abs(grid[2]-1))))
    if key not in boards:
        boards[key] = score
        print("BOARD", name, "score", score, "key", tuple(map(str,key)), "seed", seed,
              "u", u, "v", v, "grid", tuple(map(str,grid)), flush=True)
    if score == 9:
        scale = lcm(*(r.denominator for r in roots))
        ints = [int(scale*r) for r in roots]
        common = gcd(*ints)
        grid = tuple((r//common)**2 for r in ints)
        sums = tuple(sum(grid[i] for i in line) for line in LINES)
        assert len(set(grid)) == 9 and min(grid) > 0 and len(set(sums)) == 1
        print("FULL", grid, sums, flush=True)
        raise SystemExit(90)


def search(name, start, stop):
    roots = SOURCES[name]
    assert all(roots) and len({s*s for s in roots}) == len(roots)
    stats = Counter()
    boards = {}
    for ci in range(start,stop):
        center = roots[ci]
        for group in combinations([i for i in range(len(roots)) if i != ci],4):
            first,*rest = group
            for partner in rest:
                order = (first,partner,*(i for i in rest if i != partner))
                for mask in range(16):
                    corners = tuple((-1 if mask>>j & 1 else 1)*roots[i]
                                    for j,i in enumerate(order))
                    stats["configurations"] += 1
                    coeffs = eliminant(*(s-center for s in corners))
                    assert any(coeffs), (name,center,corners)
                    for k in rational_offsets(coeffs,stats):
                        stats["rational roots"] += 1
                        result = lift(center,corners,k,stats)
                        if result is not None:
                            grid,u,v = result
                            inspect_grid(name,(center,*corners),grid,u,v,stats,boards)
        print("centre",ci,"summary",sorted(stats.items()),flush=True)
    print("FINAL",name,start,stop,sorted(stats.items()),"orbits by score",
          sorted(Counter(boards.values()).items()),flush=True)


def construct(bound, slopes):
    # A symmetric input pair (a,-a) has E/D = a²+k². Choose the
    # other pair first and solve for a² instead of solving a cubic.
    values = tuple(i for i in range(-bound,bound+1) if i)
    stats = Counter()
    boards = {}
    for k in range(1,slopes+1):
        for d,e in combinations(values,2):
            stats["trials"] += 1
            g,h = d*(d+k),e*(e+k)
            if g+h == 0:
                stats["zero pair coefficient"] += 1
                continue
            a = square_root(Q(g*g+h*h,g+h)-k*k)
            if a is None:
                continue
            stats["square first offset"] += 1
            offsets = (a,-a,Q(d),Q(e))
            if len(set(offsets)) != 4:
                stats["repeated source"] += 1
                continue
            t = max(map(abs, offsets))+1
            scale = lcm(*(i.denominator for i in offsets))
            center = int(scale*t)
            corners = tuple(int(scale*(t+i)) for i in offsets)
            result = lift(center,corners,Q(scale*k),stats)
            assert result is not None
            grid,u,v = result
            inspect_grid("constructed",(center,*corners),grid,u,v,stats,boards)
    print("FINAL constructed",bound,slopes,sorted(stats.items()),"orbits by score",
          sorted(Counter(boards.values()).items()),flush=True)


if __name__ == "__main__":
    if argv[1] == "constructed":
        construct(int(argv[2]),int(argv[3]))
    else:
        search(argv[1],int(argv[2]),int(argv[3]))
