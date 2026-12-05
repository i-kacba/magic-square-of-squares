"""Exact point scan and two-step fourth-power control for the quartic family."""
from collections import Counter
from math import gcd, isqrt

from sympy import isprime

from WitnessQuarticOddInterior import ORDER, form, orbits, parts, power, rb, reconstruct, words


def completions(coeff, mask, signs, direction, stats):
    for z, q in rb.fourth_roots(direction, stats, 'Q'):
        f, h = rb.signed_errors(words(coeff, mask, z), ORDER, signs)
        assert f[0] % 2 and h[0] % 2 and rb.area(f, h) == 0
        wdir = rb.directions(rb.star(f))
        for w, r in rb.fourth_roots(wdir, stats, 'R'):
            assert rb.mul(w, f)[1] == rb.mul(w, h)[1] == 0
            yield z, q, w, r


def control():
    pgen = (2, 1)
    idx, mask, signs = (1, 0, 0, 0), (-1, 1, 1, -1), (1, 1, 1, 1)
    block = parts(rb.sq(pgen))
    coeff = tuple(block[i] for i in idx)
    quad = form(coeff, mask, signs)
    dirs = rb.rational_directions(*quad)
    z, w = power(pgen, 4), power(pgen, 16)
    direction = rb.directions(z)
    assert dirs is not None and direction in dirs
    got = tuple(completions(coeff, mask, signs, direction, Counter()))
    assert (z, 5, w, 625) in got
    grid, roots = reconstruct(coeff, mask, signs, z, w, 5**9)
    assert min(grid) > 0 and len(set(grid)) == 3
    print('CONTROL',idx,mask,signs,'quad',quad,'directions',dirs)
    print('RECOVERED',z,w,'square roots',roots,'lines',3*5**18,flush=True)


def coefficients(poly):
    return tuple(int(poly.get((k,), 0)) for k in range(poly.degree()+1))


def homogeneous(coeffs, a, b):
    value = coeffs[-1]
    scale = 1
    for c in reversed(coeffs[:-1]):
        scale *= a
        value = value*b+c*scale
    return value


def square_sieve(poly, mod):
    squares = {i*i % mod for i in range(mod)}
    odd = (len(poly)-1) % 2
    table = []
    for x in range(mod):
        row = []
        for y in range(mod):
            a, b = (x*x-y*y) % mod, 2*x*y % mod
            value = homogeneous(poly, a, b)*(a if odd else 1)
            row.append(value % mod in squares)
        table.append(row)
    return table


def split_generators(limit):
    for x in range(2,limit+1):
        for y in range(1-(x%2), x, 2):
            if y == 0 or gcd(x,y) != 1:
                continue
            p = x*x+y*y
            if isprime(p):
                yield (x,y),p
                yield (x,-y),p


def simple_root(core, generators, moduli):
    poly = coefficients(core)
    tables = [(mod, square_sieve(poly, mod)) for mod in moduli]
    odd = (len(poly)-1) % 2
    for (x,y),p in generators:
        if not all(table[x % mod][y % mod] for mod,table in tables):
            yield (x,y),p,'residue'
            continue
        a,b = x*x-y*y,2*x*y
        test = homogeneous(poly,a,b)*(a if odd else 1)
        yield (x,y),p,'square' if test >= 0 and isqrt(test)**2==test else 'integer'


def search(records, selection, limit, lower=1):
    stats = Counter()
    seen = {}
    generators = [entry for entry in split_generators(limit) if entry[0][0]>lower]
    for i,layout,orbit,kind,_,_,core,_ in records:
        if i not in selection:
            continue
        idx, mask, signs = layout
        if core not in seen:
            candidates = []
            tests = Counter()
            for pgen,p,result in simple_root(core,generators,(64,81,5,7,11,13,17,19,23,29,31)):
                tests[result] += 1
                if result == 'square':
                    candidates.append((pgen,p))
            seen[core] = tests, candidates
        tested, candidates = seen[core]
        current = tested.copy()
        for pgen,p in candidates:
            block = parts(rb.sq(pgen))
            coeff = tuple(block[k] for k in idx)
            quad = form(coeff,mask,signs)
            dirs = rb.rational_directions(*quad)
            print('POINT',i,layout,pgen,p,'directions',dirs,flush=True)
            if dirs is None:
                current['unresolved identically zero fiber'] += 1
                continue
            for direction in dirs:
                for z,q,w,r in completions(coeff,mask,signs,direction,current):
                    grid,roots = reconstruct(coeff,mask,signs,z,w,p**4*q*r)
                    valid_grid = min(grid)>0 and len(set(grid))==9
                    if valid_grid:
                        print('FULL',i,layout,pgen,'norms',p,q,r,
                              'fourth powers',z,w,'grid',grid,'roots',roots,flush=True)
                        raise SystemExit(90)
                    current['degenerate completions'] += 1
                    print('DEGENERATE',i,kind,pgen,(p,q,r),grid,roots,flush=True)
        stats.update(current)
        print('SEARCH',i,kind,'size',len(orbit),'height',(lower,limit),dict(current),flush=True)
    print('SEARCH TOTAL','orbits',len(selection),'height',(lower,limit),
          'cores',len(seen),'generators',len(generators),dict(stats),flush=True)


if __name__ == '__main__':
    from sys import argv
    from WitnessQuarticOddInterior import symbolic
    if argv[1] == 'control':
        control()
    else:
        from contextlib import redirect_stdout
        bound = int(argv[2])
        with open('WitnessQuarticOddInteriorFactor.log','w') as stream, redirect_stdout(stream):
            records = symbolic()
        selection = {i for i,*_ in records}
        search(records,selection,bound)
        from WitnessQuarticOddInterior import real_branch
        real = [(c.degree(),i) for i,layout,_,_,q,_,_,c in records if real_branch(layout,q)]
        degree, easiest = min(real)
        print('LOWEST REAL BRANCH',easiest,degree,flush=True)
        search(records,{easiest},int(argv[3]),bound)

