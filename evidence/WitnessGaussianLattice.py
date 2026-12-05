
"""Exact grid search in a four-generator Gaussian unit lattice."""

from ast import literal_eval
from collections import Counter
from pathlib import Path
import re
from itertools import product
from math import gcd, isqrt, lcm
from sys import argv

from sympy import factorint

LINES = ((0,1,2), (3,4,5), (6,7,8), (0,3,6), (1,4,7), (2,5,8), (0,4,8), (2,4,6))
EDGES = (1,3,5,7)
OLD_HEIGHT = 5_500_000
OLD_CENTER = 10**15
RESERVED = {(24,25), (5544,7225), (2184,7225), (120,169)}
SOURCES = (
    ("Bremner", (373**2,289**2,565**2,360721,425**2,23**2,205**2,527**2,222121), 1),
    ("QuadraticMap", (82369,78481,156025,179281,105625,31969,55225,132769,128881), 2),
    ("FiveRoot", (30583**2,2185168561,32335**2,1498912561,37265**2,1278447889,
                  41615**2,592191889,42919**2), 2),
    ("CenterFirst", (35578447075058966306449,5085447114854445004561,72852178187424154664665,
                     75112421904811043683441,37838690792445855325225,564959680080666967009,
                     2825203397467555985785,70591934470037265645889,40098934509832744344001), 3),
)
SQUARES_256 = frozenset(a*a % 256 for a in range(256))
SQUARES_63 = frozenset(a*a % 63 for a in range(63))


def line_sums(grid):
    return tuple(sum(grid[i] for i in line) for line in LINES)


def exact_root(n):
    r = isqrt(n)
    assert r*r == n
    return r


def generators():
    result = []
    for name, grid, i in SOURCES:
        j = 8-i
        assert min(grid) > 0 and len(set(grid)) == 9 and len(set(line_sums(grid))) == 1
        e = exact_root(grid[4])
        lo,hi = sorted(map(exact_root,(grid[i],grid[j])))
        assert lo*lo+hi*hi == 2*e*e
        a,b,c = hi+lo,hi-lo,2*e
        common = gcd(a,b,c)
        result.append((a//common,b//common,c//common))
    return result


def gaussian_factor(p):
    for a in range(1,isqrt(p)+1):
        b = isqrt(p-a*a)
        if b and a*a+b*b == p:
            return a,b
    raise AssertionError(p)


def valuation(unit, p, prime):
    a,b,c = unit
    x,y = prime
    count = 0
    while True:
        r,s = a*x+b*y,b*x-a*y
        if r % p or s % p:
            break
        a,b = r//p,s//p
        count += 1
    while c % p == 0:
        c //= p
        count -= 1
    return count


def generator_audit():
    units = generators()
    factors = [factorint(c) for _,_,c in units]
    unique = max(set(factors[-1])-set.union(*(set(f) for f in factors[:-1])))
    primes = (5,13,257,unique)
    for (name,grid,i),unit,fs in zip(SOURCES,units,factors):
        print("SOURCE",name,"opposite indices",i,8-i,"root unit",unit,
              "hypotenuse factors",sorted(fs.items()),flush=True)
    for i,p in enumerate(primes):
        prime = gaussian_factor(p)
        row = tuple(valuation(u,p,prime) for u in units)
        assert row[i] and not any(row[:i])
        print("VALUATION",p,prime,row,flush=True)


def multiply(left,right):
    a,b,c = left
    x,y,z = right
    r,s,t = a*x-b*y,a*y+b*x,c*z
    common = gcd(r,s,t)
    return r//common,s//common,t//common


def offsets(bound):
    powers = []
    for u in generators():
        tab = {0:(1,0,1)}
        for n in range(1,bound+1):
            a,b,c = tab[n] = multiply(tab[n-1],u)
            tab[-n] = (a,-b,c)
        powers.append(tab)
    lattice = []
    for n in product(range(-bound,bound+1),repeat=4):
        if next((k for k in n if k),0) <= 0:
            continue
        u = (1,0,1)
        for tab,k in zip(powers,n):
            u = multiply(u,tab[k])
        a,b,c = u
        d = abs(2*a*b)
        assert a*a+b*b == c*c and gcd(d,c*c) == 1 and 0 < d < c*c
        banned = c == 289 or (d,c*c) in RESERVED
        lattice.append((max(map(abs,n)), n, c, d, banned, a, b))
    lattice.sort()
    assert len({(p[2],p[3]) for p in lattice}) == len(lattice)
    return lattice


def square(n):
    if n & 255 not in SQUARES_256 or n % 63 not in SQUARES_63:
        return False
    r = isqrt(n)
    return r*r == n


def report(label,data):
    if data is None:
        return
    _,state = data
    left,right,c,x,y,checked = state
    m = c*c
    grid = (m+x,m-x-y,m+y,m-x+y,m,m+x-y,m-y,m+x+y,m-x)
    assert min(grid) > 0 and len(set(grid)) == 9 and gcd(*grid) == 1
    sums = line_sums(grid)
    assert sums == (3*m,)*8
    for i, val in enumerate(grid):
        r = isqrt(val)
        assert (r*r == val) == (checked[EDGES.index(i)] if i in EDGES else True)
    print(label,"score",5+sum(checked),"vectors",(left[1],right[1]),
          "unit-hypotenuses",(left[2],right[2]),"unit-triples",
          ((left[5],left[6],left[2]),(right[5],right[6],right[2])),
          "center",c,"offset-numerators",(x,y),"edges",checked,
          "grid",grid,"sums",sums,flush=True)


def scan(bound,start,stop):
    lattice = offsets(bound)
    assert 0 <= start < stop <= len(lattice)
    print("SCOPE",bound,start,stop,"units",len(lattice),
          "height range",(min(p[2] for p in lattice),max(p[2] for p in lattice)),flush=True)
    compare = Counter()
    best = None
    high = None
    max_center = 0
    for i in range(start,stop):
        right = lattice[i]
        _,_,d,b,ban,_,_ = right
        for j in range(i):
            left = lattice[j]
            _,_,c,a,ban2,_,_ = left
            compare["pairs"] += 1
            if ban or ban2:
                compare["reserved"] += 1
                continue
            if max(c,d) <= OLD_HEIGHT:
                compare["old height"] += 1
                continue
            common = gcd(c,d)
            root = c//common*d
            if root <= OLD_CENTER:
                compare["old center"] += 1
                continue
            x,y = a*(d//common)**2,b*(c//common)**2
            m = root*root
            if x+y >= m:
                compare["nonpositive"] += 1
                continue
            if x == 2*y or y == 2*x:
                compare["collision"] += 1
                continue
            s,t = x+y,x-y
            checked = (square(m-s),square(m-t),square(m+t),square(m+s))
            score = sum(checked)
            max_center = max(max_center,root)
            compare["squares "+str(5+score)] += 1
            compare["both above old height"] += min(c,d) > OLD_HEIGHT
            if score == 4 or best is None or (score,-root) > best[0]:
                best = (score,-root),(left,right,root,x,y,checked)
            if min(c,d) > OLD_HEIGHT and (high is None or (score,-root) > high[0]):
                high = (score,-root),(left,right,root,x,y,checked)
            if score == 4:
                report("FULL",best)
                raise SystemExit(90)
    report("BEST",best)
    report("BEST BOTH HIGH",high)
    print("FINAL",bound,start,stop,sorted(compare.items()),"max tested center",max_center,flush=True)


def summarize():
    rows, best, high = [], [], []
    for path in sorted(Path(".").glob("WitnessGaussianLatticeB*.log")):
        for line in path.read_text().splitlines():
            if line.startswith("FINAL "):
                raw, _, maximum = line.partition(" max tested center ")
                _, b, start, stop, data = raw.split(" ",4)
                rows.append((int(start),int(stop),int(b),Counter(dict(literal_eval(data))),int(maximum)))
            elif line.startswith("BEST "):
                score, center = map(int,re.search(r"score (\d+).* center (\d+)",line).groups())
                (high if line.startswith("BEST BOTH HIGH ") else best).append((score,-center,line))
    end = 0
    totals = Counter()
    shells = {}
    for start,stop,b,counts,max_center in sorted(rows):
        assert start == end and counts["pairs"] == (stop*(stop-1)-start*(start-1))//2
        end = stop
        totals.update(counts)
        shells.setdefault(b,Counter()).update(counts)
    assert end == 7320 and totals["pairs"] == 26787540
    for b,counts in sorted(shells.items()):
        print("SHELL",b,sorted(counts.items()))
    print("TOTAL",sorted(totals.items()),"max tested center",max(row[-1] for row in rows))
    print("GLOBAL",max(best)[-1])
    print("GLOBAL",max(high)[-1])


if __name__ == "__main__":
    if argv[1] == "summary":
        summarize()
    elif argv[1] == "audit":
        generator_audit()
    else:
        scan(*map(int,argv[1:]))
