"""Recover the two free Gaussian prime blocks in a p^3*q*r signature."""
from collections import Counter
from itertools import combinations, product
from math import gcd

import WitnessResidualFourBlock as rb

SIGNS = tuple((1, *s) for s in product((1, -1), repeat=3))
PRIMES = ((17, 8), (19, 10), (21, 10))


def power(z, n):
    value = (1, 0)
    while n:
        if n % 2:
            value = rb.mul(value, z)
        z = rb.sq(z)
        n //= 2
    return value


def cubed_parts(p):
    powers = tuple(power(p, i) for i in range(13))
    return tuple(rb.mul(powers[2*t], rb.star(powers[12-2*t])) for t in range(7))


def layouts():
    for j, t in product(range(4), (1, 2, 4, 5)):
        for e in product((0, 6), repeat=3):
            inds = (*e[:j], t, *e[j:])
            for mask in SIGNS:
                # Identical oriented columns give equal absolute offsets.
                if len(set(zip(inds, mask))) < 4:
                    continue
                yield inds, mask


def words(coeff, mask, z):
    return tuple(rb.mul(c, z if s == 1 else rb.star(z)) for c, s in zip(coeff, mask))


def form(coeff, mask, signs):
    u = coeff
    v = words(coeff, mask, (0, 1))
    return rb.quadratic(u, v, tuple(range(4)), signs)


def reconstruct(coeff, mask, signs, z, w, centre):
    v = tuple(s*rb.mul(w, u)[1] for s,u in zip(signs, words(coeff, mask, z)))
    a,b,c,d = v
    assert c == a+b and d == a-b
    m = centre**2
    grid = (m+a,m-a-b,m+b,m-a+b,m,m+a-b,m-b,m+a+b,m-a)
    roots = tuple(rb.integer_root(n) for n in grid)
    assert all(r is not None for r in roots)
    assert all(sum(grid[i] for i in line) == 3*m for line in rb.LINES)
    return grid, roots


def forced_collision(coeff, mask, signs):
    # Coordinates are Re/Im(WZ), Re/Im(W*conj(Z)).
    rows = []
    for (x,y), m, s in zip(coeff,mask,signs):
        row = (s*y,s*x)
        rows.append((*row,0,0) if m == 1 else (0,0,*row))
    a,b,c,d = rows
    F = tuple(z-x-y for x,y,z in zip(a,b,c))
    H = tuple(z-x+y for x,y,z in zip(a,b,d))
    line = F if any(F) else H
    pivot = next(i for i,v in enumerate(line) if v)

    def forced(row):
        return all(line[pivot]*r == row[pivot]*v for v,r in zip(line,row))

    assert forced(F) and forced(H)
    return any(forced(row) for row in rows) or any(
        forced(tuple(u+s*v for u,v in zip(rows[i],rows[j])))
        for (i,j),s in product(combinations(range(4),2),(-1,1)))


def recover(coeff, mask, signs, p, totals, examples, layout):
    quad = form(coeff, mask, signs)
    directions = rb.rational_directions(*quad)
    swapped = False
    if directions is None:
        totals['first form identically zero'] += 1
        # Orient each column at Q instead of R by conjugating the negative Q columns.
        coeff = tuple(c if s == 1 else rb.star(c) for c,s in zip(coeff,mask))
        signs = tuple(a*b for a,b in zip(signs,mask))
        quad = form(coeff, mask, signs)
        directions = rb.rational_directions(*quad)
        swapped = True
    if directions is None:
        totals['both forms identically zero'] += 1
        if not forced_collision(coeff,mask,signs):
            raise AssertionError(('unresolved double identity',*layout))
        totals['forced collisions in double identities'] += 1
        return
    if not directions:
        totals['no rational direction'] += 1
        return
    totals['forms with rational directions'] += 1
    for direction in directions:
        totals['direction occurrences'] += 1
        for z,q in rb.fourth_roots(direction,totals,'first free'):
            if gcd(p,q)!=1 or rb.factors(q)!=(q,):
                totals['first free not a fresh prime'] += 1
                if 'first' not in examples:
                    examples.add('first')
                    print('FIRST FOURTH',*layout,quad,direction,z,q,flush=True)
                continue
            totals['first free prime'] += 1
            f,h = rb.signed_errors(words(coeff,mask,z),tuple(range(4)),signs)
            assert f[0]%2 and h[0]%2 and rb.area(f,h)==0
            d = rb.directions(rb.star(f))
            print('FIRST PRIME',*layout,quad,direction,z,q,'second direction',d,flush=True)
            for w,r in rb.fourth_roots(d,totals,'second free'):
                if gcd(p*q,r)!=1 or rb.factors(r)!=(r,):
                    totals['second free not a fresh prime'] += 1
                    continue
                totals['prime completions'] += 1
                grid,roots = reconstruct(coeff,mask,signs,z,w,p**3*q*r)
                if min(grid)>0 and len(set(grid))==9:
                    print('FULL',*layout, 'swapped',swapped,'blocks',z,w,'primes',q,r,
                          'grid',grid,'roots',roots,flush=True)
                    raise SystemExit(90)
                totals['colliding or zero grids'] += 1
                print('DEGENERATE',*layout,z,w,grid,roots,flush=True)


def search(pgen):
    p = rb.norm(pgen)
    assert rb.factors(p) == (p,) and p%4 == 1
    parts = cubed_parts(pgen)
    print('FIXED',pgen,'p',p,'p^3',p**3,flush=True)
    totals = Counter()
    examples = set()
    for inds,mask in layouts():
        coeff = tuple(parts[t] for t in inds)
        for signs in SIGNS:
            totals['forms'] += 1
            recover(coeff,mask,signs,p,totals,examples,(pgen,inds,mask,signs))
    print('FINAL',p,dict(totals),flush=True)


def large_prime():
    for x,y in product(range(337,346),range(1,19)):
        if (x+y)%2 and rb.factors(rb.norm((x,y))) == (rb.norm((x,y)),):
            return x,y
    raise AssertionError('no large prime in the box')


def control():
    z,w = rb.fourth((2,-1)),rb.fourth((2,1))
    inds = (3,4,2,0)
    mask = (1,1,-1,-1)
    signs = (1,1,1,1)
    coeff = tuple(cubed_parts((2,1))[t] for t in inds)
    quad = form(coeff,mask,signs)
    directions = rb.rational_directions(*quad)
    zdir = rb.directions(z)
    assert directions is not None and zdir in directions
    f,h = rb.signed_errors(words(coeff,mask,z),tuple(range(4)),signs)
    assert rb.area(f,h)==0 and rb.mul(w,f)[1]==rb.mul(w,h)[1]==0
    wdir = rb.directions(rb.star(f))
    assert (z,5) in rb.fourth_roots(zdir,Counter(),'first')
    assert (w,5) in rb.fourth_roots(wdir,Counter(),'second')
    grid,roots = reconstruct(coeff,mask,signs,z,w,5**5)
    assert min(grid)>0 and len(set(grid))==3
    print('RECOVERY CONTROL',inds,mask,signs,quad,directions,z,w,wdir,grid,roots,flush=True)

    coeff = ((1,0),(0,1),(-1,1),(-1,-1))
    totals = Counter()
    recover(coeff,mask,signs,1,totals,set(),('single identity control',))
    assert totals['first form identically zero']==1 and totals['first free trivial norm']==1
    print('SINGLE-IDENTITY CONTROL',coeff,mask,signs,dict(totals),flush=True)

    coeff = cubed_parts((1,0))[:4]
    mask = (1,-1,-1,-1)
    signs = (1,1,1,-1)
    totals = Counter()
    recover(coeff,mask,signs,1,totals,set(),('double identity control',))
    assert totals['forced collisions in double identities']==1
    print('DOUBLE-IDENTITY CONTROL',coeff,mask,signs,dict(totals),flush=True)


def factor():
    from sympy.polys.rings import ring
    from sympy.polys.domains import ZZ

    R,s = ring('s',ZZ)
    parts = tuple(rb.mul(power((R.one,s),t),power((R.one,-s),6-t)) for t in range(7))
    distinct = Counter()
    for inds,mask in layouts():
        coeff = tuple(parts[t] for t in inds)
        for signs in SIGNS:
            a,b,c = form(coeff,mask,signs)
            disc = b*b-4*a*c
            distinct[disc] += 1
    cores = Counter()
    degrees = Counter()
    for disc,count in distinct.items():
        if not disc:
            cores['zero'] += count
            continue
        content,factors = disc.factor_list()
        core = R(content)
        for f,e in factors:
            if e%2:
                core *= f
        # Ignore the square part of the integer content as well.
        n = abs(content)
        r = 2
        while r*r <= n:
            while n%(r*r)==0:
                n //= r*r
                core = core.quo_ground(r*r)
            r += 1
        cores[str(core)] += count
        degrees[core.degree()] += 1
    print('SYMBOLIC',len(distinct),'distinct discriminants',len(cores),'square classes',flush=True)
    print('DEGREES',sorted(degrees.items()),flush=True)
    for core,count in sorted(cores.items()):
        print(count,core,flush=True)


def residue_cover():
    pgen = PRIMES[0]
    parts = cubed_parts(pgen)
    remaining = Counter()
    for inds,mask in layouts():
        coeff = tuple(parts[t] for t in inds)
        for signs in SIGNS:
            a,b,c = form(coeff,mask,signs)
            remaining[b*b-4*a*c] += 1
    moduli = [m for m in range(3,132,2) if rb.factors(m)==(m,)]
    product_moduli = 1
    print('RESIDUE CLASS',pgen,len(remaining),'distinct discriminants',flush=True)
    while remaining:
        def nonresidues(m):
            return [d for d in remaining if pow(d%m,(m-1)//2,m)==m-1]

        m = max(moduli,key=lambda m:len(nonresidues(m)))
        covered = nonresidues(m)
        assert covered
        layouts_covered = sum(remaining.pop(d) for d in covered)
        print('MODULUS',m,len(covered),'discriminants',layouts_covered,'layouts',flush=True)
        moduli.remove(m)
        product_moduli *= m
    print('MODULUS PRODUCT',product_moduli,flush=True)


if __name__ == '__main__':
    from sys import argv

    if argv[1] == 'large':
        search(large_prime())
    elif argv[1] == 'control':
        control()
    elif argv[1] == 'factor':
        factor()
    elif argv[1] == 'residues':
        residue_cover()
    else:
        search(PRIMES[int(argv[1])])
