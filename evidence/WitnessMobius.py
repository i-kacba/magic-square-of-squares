
"""Exact search of common nonconstant Möbius transforms of signed root grids."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import gcd, lcm
from sys import argv

from sympy import Poly, QQ, Symbol, ZZ

from WitnessRootRotations import SEEDS

x = Symbol("x")
LINES = (
    (0, 1, 2), (3, 4, 5), (6, 7, 8),
    (0, 3, 6), (1, 4, 7), (2, 5, 8),
    (0, 4, 8), (2, 4, 6),
)
PRIMES = (1009, 1013, 1019)


def signed_roots(seed, mask):
    others = iter(range(8))
    return tuple(
        -a if i != 4 and mask >> next(others) & 1 else a
        for i, a in enumerate(a for row in seed for a in row)
    )


def line_sums(values):
    return tuple(sum(values[k] for k in line) for line in LINES)


def orbit_key(values):
    norm = tuple(v/values[4] for v in values)
    return min(
        tuple(norm[3*r+c] for r,c in
              ((j,i) if swap else (i,j) for i in rows for j in cols))
        for swap,rows,cols in product((False,True), ((0,1,2),(2,1,0)), ((0,1,2),(2,1,0)))
    )


SEED_ORBITS = {orbit_key(tuple(Q(r*r) for row in seed for r in row))
               for seed in SEEDS.values()}


def display_hit(name, mask, pole, z, roots):
    values = tuple(r*r for r in roots)
    counts = Counter(line_sums(values))
    score = max(counts.values())
    if score < 7 or min(values) <= 0 or len(set(values)) < 9:
        print("DEGENERATE", name, mask, "pole", pole, "z", z, "zeros", values.count(0),
              "distinct", len(set(values)), flush=True)
        return "invalid"
    den = lcm(*(r.denominator for r in roots))
    integer_roots = [int(den*r) for r in roots]
    common = gcd(*integer_roots)
    squares = tuple((r//common)**2 for r in integer_roots)
    sums = line_sums(squares)
    assert min(squares) > 0 and len(set(squares)) == 9
    assert max(Counter(sums).values()) == score
    if score == 8:
        assert len(set(sums)) == 1
        print("FULL", name, mask, "pole", pole, "z", z, "grid", squares, "sums", sums,
              flush=True)
        raise SystemExit(90)
    print("SEVEN", name, mask, "pole", pole, "z", z, "grid", squares, "sums", sums,
          flush=True)
    return "old-seven" if orbit_key(values) in SEED_ORBITS else "new-seven"


def affine(roots, keep):
    u = line_sums(roots)
    v = line_sums(tuple(a*a for a in roots))
    anchor = keep[0]
    z = None
    for i in keep[1:]:
        d, e = u[i]-u[anchor], v[i]-v[anchor]
        if d == 0:
            if e != 0:
                return ()
        else:
            t = Q(-e, 2*d)
            if z is not None and z != t:
                return ()
            z = t
    # Two distinct intersecting triples of distinct roots cannot share
    # both their root sum and their sum of squares.
    assert z is not None
    return (z,)


def evaluators(roots):
    la = [Poly(x-a, x, domain=ZZ) for a in roots]
    P = Poly(1, x, domain=ZZ)
    for f in la:
        P *= f
    # P times the sum of reciprocals 1/(s-c).
    numerators = [-sum((P.exquo(la[k]) for k in line), Poly(0, x, domain=ZZ))
                  for line in LINES]

    @cache
    def contrast(anchor, i):
        n = numerators[i]-numerators[anchor]
        return n, n.diff()

    @cache
    def wronskian(anchor, i, j):
        n, nd = contrast(anchor, i)
        m, md = contrast(anchor, j)
        w = nd*m-md*n
        assert not w.is_zero
        return w.primitive()[1]

    return P, contrast, wronskian


def modular_unit(polys, p):
    """Coprime reductions with a preserved leading coefficient imply coprimality."""
    g = Poly(0, x, modulus=p)
    preserved = False
    for w in polys:
        reduced = w.set_modulus(p)
        preserved |= reduced.degree() == w.degree()
        g = g.gcd(reduced)
        if preserved and g.degree() == 0:
            return True
    return False


def elimination(roots, keep, P, contrast, wronskian, counts):
    a, *others = keep
    def polys():
        return (wronskian(a, i, j) for i, j in combinations(others, 2))
    for p in PRIMES:
        if len({s % p for s in roots}) != 9:
            continue
        if modular_unit(polys(), p):
            counts[f"unit mod {p}"] += 1
            return
    g = Poly(0, x, domain=QQ)
    for w in polys():
        g = g.gcd(w.to_field())
        if g.degree() == 0:
            counts["exact unit"] += 1
            return
    counts[f"exact degree {g.degree()}"] += 1
    for r in g.ground_roots():
        c = Q(r)
        if c in roots:
            counts["discarded pole"] += 1
            continue
        pairs = [(n.eval(r), nd.eval(r)) for i in others for n, nd in (contrast(a, i),)]
        pivot = next(((n, nd) for n, nd in pairs if n != 0), None)
        if pivot is None:
            # At a genuine free z all reciprocal sums and sums of squares
            # would agree for two intersecting triples of distinct values.
            assert any(nd != 0 for _, nd in pairs)
            counts["zero D rejected"] += 1
            continue
        n, nd = pivot
        ratio = nd/n
        if any(nd != ratio*n for n, nd in pairs):
            counts["incompatible"] += 1
            continue
        z = Q((P.diff().eval(r)/P.eval(r)-ratio)/2)
        yield c, z


def run(name, start, stop):
    seed = SEEDS[name]
    counts = Counter()
    full_counts = Counter()
    groups = [tuple(range(8))]+[tuple(i for i in range(8) if i != omit) for omit in range(8)]
    key = line_sums(tuple(a*a for row in seed for a in row))
    assert key[:7] == (key[0],)*7 and key[7] != key[0]
    print(name, "masks", start, stop, "identity lines", key, flush=True)
    for mask in range(start, stop):
        roots = signed_roots(seed, mask)
        assert len({a*a for a in roots}) == 9 and all(roots)
        P, contrast, wronskian = evaluators(roots)
        seen = set()
        for keep in groups:
            eliminated = counts if len(keep) == 7 else full_counts
            for z in affine(roots, keep):
                if z == 0:
                    eliminated["affine scale"] += 1
                    continue
                eliminated[display_hit(name, mask, None, z, tuple(Q(s)+z for s in roots))] += 1
            for c, z in elimination(roots, keep, P, contrast, wronskian, eliminated):
                if (c, z) in seen:
                    continue
                seen.add((c, z))
                new_roots = tuple(z+1/(s-c) for s in roots)
                lines = line_sums(tuple(r*r for r in new_roots))
                assert all(lines[i] == lines[keep[0]] for i in keep)
                eliminated[display_hit(name, mask, c, z, new_roots)] += 1
        if (mask+1) % 32 == 0:
            print("finished mask", mask, flush=True)
    print("eight", sorted(full_counts.items()), "seven", sorted(counts.items()), flush=True)


if __name__ == "__main__":
    run(argv[1], int(argv[2]), int(argv[3]))
