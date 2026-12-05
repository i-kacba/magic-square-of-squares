"""One fixed-offset slice of the semimagic row chart, and exact catalogue assembly."""
from ast import literal_eval
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd, isqrt, lcm
from pathlib import Path
import sys

ROOT = Path(__file__).parent
WORKSHOP = ROOT.parent.parent / 'magic-square-squares'
CELLS = [(1, 0), (-1, -1), (0, 1), (-1, 1), (0, 0), (1, -1), (0, -1), (1, 1), (-1, 0)]
SYMMETRIES = [tuple(CELLS.index((s*y,t*x) if swap else (s*x,t*y)) for x,y in CELLS)
              for s,t,swap in product((-1,1),(-1,1),(False,True))]


def root(n):
    if n > 0:
        r = isqrt(n)
        if r*r == n:
            return r
    return 0


def shape(bits):
    return min(''.join(str(bits >> j & 1) for j in g) for g in SYMMETRIES)


def normalize(m, a, b):
    a, b = sorted((abs(a),abs(b)), reverse=True)
    if not (a > b > 0 and a != 2*b and a+b < m):
        return
    roots = [root(m+i*a+j*b) for i,j in CELLS]
    if sum(bool(r) for r in roots) < 6:
        return
    c = gcd(*roots)
    odd = c // (c & -c)
    assert all(v % (odd*odd) == 0 for v in (m,a,b))
    g = odd
    while 2*g <= c and all(v % (4*g*g) == 0 for v in (m,a,b)):
        g *= 2
    return m//(g*g), a//(g*g), b//(g*g), sum(1<<j for j,r in enumerate(roots) if r)


def row_chart(bound):
    # In additive coordinates, impose h=-d. Two populated rows must be
    # progressions having the same square step; the second diagonal fixes
    # the midpoint relation across rows, so extrapolation is exact.
    kernels = [0] + list(range(1,2*bound+1))
    for p in range(2, isqrt(2*bound)+1):
        if kernels[p] != p:
            continue
        for j in range(p*p, 2*bound+1, p*p):
            while kernels[j] % (p*p) == 0:
                kernels[j] //= p*p
    buckets = defaultdict(list)
    for p in range(2,bound+1):
        for q in range(1,p):
            if (p-q)%2 == 0 or gcd(p,q) != 1:
                continue
            step = 4*p*q*(p+q)*(p-q)
            k = kernels[p]  # Factors below are pairwise coprime for opposite parity.
            k *= kernels[q]*kernels[p+q]*kernels[p-q]
            s = isqrt(step//k)
            assert s*s*k == step
            buckets[k].append((p*p+q*q,s))
    for k,bucket in buckets.items():
        for (x,r),(y,s) in combinations(bucket,2):
            v = lcm(r,s)
            b = k*v*v
            X,Y = (x*(v//r))**2,(y*(v//s))**2
            if X == Y:
                continue
            yield X,Y-X,b
            yield Y,X-Y,b
            if (X+Y)%2:
                X,Y,b=4*X,4*Y,4*b
            yield (X+Y)//2,(X-Y)//2,b


def archives():
    with (WORKSHOP/'witness/seed_complement_census.log').open() as f:
        for line in f:
            if line.startswith('SEED '):
                e,a,b,*_ = literal_eval(line[5:])
                yield e*e,a,b
    with (WORKSHOP/'WitnessPairedCircleGraphScan56.log').open() as f:
        for line in f:
            if line.startswith('HIT '):
                _,_,_,_,_,a,b,*_ = literal_eval(line[4:])
                a,b=Fraction(a),Fraction(b)
                n=lcm(a.denominator,b.denominator)
                scale=n
                for d in (a.denominator,b.denominator):
                    # No factorization required when both denominators are squares.
                    if isqrt(d)**2 != d:
                        break
                else:
                    scale=lcm(isqrt(a.denominator),isqrt(b.denominator))
                m=scale*scale
                yield m,int(m*a),int(m*b)


def main(bound):
    result=defaultdict(set)
    for name in ('center','one','nocenter'):
        for line in (ROOT/f'{name}.tsv').read_text().splitlines():
            m,a,b,bits=map(int,line.split()[:4])
            assert (m,a,b,bits)==normalize(m,a,b),line
            result[m,a,b,bits].add(name)
    for name,grids in [('two-rows',row_chart(bound)),('archive',archives())]:
        for m,a,b in grids:
            row=normalize(m,a,b)
            if row:
                result[row].add(name)
    out=ROOT/'grids.tsv'
    with out.open('w') as f:
        print('shape\tm\ta\tb\tmask\tsources',file=f)
        for (m,a,b,bits),sources in sorted(result.items(),key=lambda kv:(shape(kv[0][-1]),kv[0])):
            print(shape(bits),m,a,b,bits,','.join(sorted(sources)),sep='\t',file=f)
    print('shape_counts', sorted(Counter(shape(row[-1]) for row in result).items()))
    print('source_counts', sorted(Counter(s for names in result.values() for s in names).items()))
    print('grids',len(result),'square_counts',Counter(row[-1].bit_count() for row in result))
    theoretical={shape(sum(1<<i for i in idx)) for idx in combinations(range(9),6)}
    assert theoretical <= {shape(row[-1]) for row in result}


if __name__ == '__main__':
    main(int(sys.argv[1]))
