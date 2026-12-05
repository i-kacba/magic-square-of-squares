"""Ordered Taylor coefficient ranks, from the root/spin equations."""
import argparse
import gzip
from collections import defaultdict
from functools import reduce
from itertools import combinations, combinations_with_replacement, product
from operator import mul

from sage.all import GF, QQ, ZZ, PolynomialRing, matrix, vector


CELLS = list(product((-1, 0, 1), repeat=2))
LINES = [
    [(i, j) for j in (-1, 0, 1)] for i in (-1, 0, 1)
] + [
    [(i, j) for i in (-1, 0, 1)] for j in (-1, 0, 1)
] + [[(i, i) for i in (-1, 0, 1)], [(i, -i) for i in (-1, 0, 1)]]
SLOPES = [(0, 1), (1, 0), (1, 1), (1, -1), (1, 2), (1, -2), (2, 1), (2, -1)]


def prod(items):
    return reduce(mul, items, 1)


def model(cover):
    root_ring = PolynomialRing(QQ, names=['a', 'b'] + [f'r{k}' for k in range(8)])
    a, b, *noncentral = root_ring.gens()
    roots = dict(zip([p for p in CELLS if p != (0, 0)], noncentral))
    roots[0, 0] = root_ring.one()
    square = [1 + i*a + j*b for i, j in CELLS if (i, j) != (0, 0)]
    g, h, diff = [], [], []
    for x, w, y in LINES:
        g.append(2*roots[w] + roots[x] + roots[y])
        h.append(2*roots[w] - roots[x] - roots[y])
        diff.append(roots[x] - roots[y])
    coordinate = [(f'x{p}', roots[p], ()) for p in CELLS]
    if cover:
        for i, j in combinations(range(8), 2):
            for vi, vj in product((False, True), repeat=2):
                name = f'{"v" if vi else "u"}{i+1}{"v" if vj else "u"}{j+1}'
                coordinate.append((name, root_ring.one(), ((i, vi), (j, vj))))
    return root_ring, square, g, h, diff, coordinate


def monomial_basis(cover, degree):
    ring, square, g, h, diff, coords = model(cover)
    groups = defaultdict(list)

    def reduce_roots(polynomial):
        reduced = ring.zero()
        for exp, coeff in polynomial.dict().items():
            parity = (exp[0], exp[1], *(p % 2 for p in exp[2:]))
            reduced += coeff * ring.monomial(*parity) * prod(
                pow(sq, k//2) for sq, k in zip(square, exp[2:]) if k >= 2
            )
        return reduced

    for columns in combinations_with_replacement(range(len(coords)), degree):
        selected = [coords[i] for i in columns]
        spin = defaultdict(list)
        for _, _, factors in selected:
            for i, v in factors:
                spin[i].append(v)
        numerator = prod(c for _, c, _ in selected)
        mask = []
        for i, v in spin.items():
            while len(v) >= 2:
                pair = v.pop(), v.pop()
                numerator *= h[i] if all(pair) else diff[i] if any(pair) else g[i]
            if v:
                # Represent the character as product(u_i/g_i). The common
                # denominator is harmless for rank and g_i has constant 4.
                mask.append(i)
                numerator *= diff[i] if v[0] else g[i]
        groups[tuple(sorted(mask))].append((columns, reduce_roots(numerator).dict()))

    indices = []
    sizes = defaultdict(list)
    for mask, group in sorted(groups.items()):
        terms = sorted(set.union(*(set(polynomial) for _, polynomial in group)))
        exact = matrix(QQ, [[poly.get(exp, 0) for exp in terms] for _, poly in group])
        picked = exact.T.pivots()
        indices.extend(group[k][0] for k in picked)
        sizes[len(mask)].append(len(picked))
    print("exact deck-block dimensions:", {
        k: {n: v.count(n) for n in sorted(set(v))} for k, v in sizes.items()
    }, flush=True)
    return [c[0] for c in coords], indices


class Taylor:
    def __init__(self, field, order):
        self.order = order
        self.stride = 2*order + 1
        self.ring = PolynomialRing(field, 's')
        self.term = [(i, d-i) for d in range(order) for i in range(d+1)]
        self.index = [i + j*self.stride for i, j in self.term]

    def truncate(self, pol, n):
        s = self.stride
        result = self.ring.zero()
        for j in range(n):
            piece = pol.shift(-j*s).truncate(n-j)
            if piece:
                result += piece.shift(j*s)
        return result

    def times(self, a, b):
        return self.truncate(a*b, self.order)

    def inverse(self, a):
        h = self.ring(1/a[0])
        n = 1
        while n < self.order:
            n = min(2*n, self.order)
            h = self.truncate(h*(2 - self.truncate(a*h, n)), n)
        return h

    def sqrt(self, a, initial):
        h = self.ring(initial)
        n = 1
        while n < self.order:
            n = min(2*n, self.order)
            short = Taylor(self.ring.base_ring(), n)
            # inverse with the same encoding, but only to the current precision
            short.stride = self.stride
            h = self.truncate((h + self.truncate(a*short.inverse(h), n))/2, n)
        return h

    def coordinates(self, cover, scales=None, slope=None):
        s = self.ring.gen()
        a, b = (s, s**self.stride) if slope is None else (s*slope[0], s*slope[1])
        roots = {p: self.sqrt(1 + 8*p[0]*a + 8*p[1]*b, 1) for p in CELLS}
        values = [roots[p] for p in CELLS]
        signs = [1]*8 if scales is None else scales
        if cover:
            spin = []
            for (x, w, y), sign in zip(LINES, signs):
                u = self.sqrt(2*roots[w] + roots[x] + roots[y], 2)
                v = self.times(roots[x] - roots[y], self.inverse(u))
                assert self.times(u, v) == roots[x] - roots[y]
                assert self.times(v, v) == 2*roots[w] - roots[x] - roots[y]
                spin.append([sign*u, sign*v])
            for i, j in combinations(range(8), 2):
                values.extend(self.times(a, b) for a, b in product(spin[i], spin[j]))
        # Direct equation check at p provides a branch/parameter control.
        for i, j in CELLS:
            assert self.times(roots[i, j], roots[i, j]) == self.truncate(
                1 + 8*i*a + 8*j*b, self.order
            )
        return values

    def rows(self, coordinates, basis, selected_terms=None):
        cache = {(): self.ring.one()}
        indices = self.index if selected_terms is None else [self.index[t] for t in selected_terms]
        for columns in basis:
            prefix = columns[:-1]
            if prefix not in cache:
                cache[prefix] = reduce(self.times, [coordinates[i] for i in prefix])
            pol = cache[prefix]*coordinates[columns[-1]]
            coeff = pol.list()
            yield [coeff[i] if i < len(coeff) else 0 for i in indices]


def restrictions(math_matrix, term, pivots, degree, cover):
    if len(pivots) > len(term):
        raise ValueError("unexpected rank")
    selected = math_matrix.matrix_from_rows(pivots)
    field = math_matrix.base_ring()
    restrictions_ = []
    targets = []
    groups = defaultdict(list)
    for index, (i, j) in enumerate(term):
        groups[i+j].append((index, i, j))
    for slope in SLOPES:
        cap = len(groups) - 1
        if 0 in slope:
            cap = (16 if cover else 2)*degree
        for d in range(cap+1):
            combined = vector(field, math_matrix.ncols())
            for index, i, j in groups[d]:
                weight = slope[0]**i*slope[1]**j
                if weight:
                    combined += weight*math_matrix.row(index)
            restrictions_.append(combined)
            targets.append((slope, d))
    result = selected.T.solve_right(matrix(field, restrictions_).T)
    cutoff = defaultdict(int)
    witnesses = defaultdict(list)
    nu = sum(term[pivots[-1]])
    for (slope, d), coeff in zip(targets, result.columns()):
        use = max((sum(term[pivots[i]]) + 1 for i in coeff.nonzero_positions()), default=0)
        cutoff[slope] = max(cutoff[slope], use)
        if use > nu:
            witnesses[slope].append(d)
    print("restriction cutoff (nonaxes provisional):", dict(cutoff))
    print("nonzero restriction orders available on t=nu kernel:", dict(witnesses))


def check_top_kernel(grid, term, basis, cover, nu):
    """Lift and check the modular kernel at the highest nonzero order."""
    from sage.all import gcd, lcm

    over_q = Taylor(QQ, nu+1)
    coordinates = over_q.coordinates(cover)
    count = 0
    with gzip.open("x2-top-kernel.txt.gz", "wt") as out:
        for parity in product(range(2), repeat=2):
            terms = [k for k, (i, j) in enumerate(term)
                     if (i%2, j%2) == parity and i+j <= nu]
            nlow = sum(sum(term[k]) < nu for k in terms)
            mod = grid.matrix_from_rows(terms)
            independent = mod.pivots()
            mod_low = mod.matrix_from_columns(independent)[:nlow]
            row_keys, col_keys = list(mod_low.T.pivots()), list(mod_low.pivots())
            free_keys = sorted(set(range(mod_low.ncols())) - set(col_keys))
            print("parity", parity, "free columns", len(free_keys), flush=True)
            if not free_keys:
                continue
            monomials = [basis[k] for k in independent]
            exact = matrix(ZZ, list(over_q.rows(coordinates, monomials, terms))).T
            square = exact.matrix_from_rows_and_columns(row_keys, col_keys)
            rhs = -exact.matrix_from_rows_and_columns(row_keys, free_keys)
            # Divide each equation by its content, including the RHS.
            rows = [list(a)+list(b) for a,b in zip(square.rows(),rhs.rows())]
            contents = [gcd(r) for r in rows]
            primitive = matrix(ZZ, [[v//d for v in r] for r, d in zip(rows, contents)])
            solution = primitive[:, :len(col_keys)].solve_right(primitive[:, len(col_keys):])
            for key, col in zip(free_keys, solution.columns()):
                v = vector(QQ, len(monomials))
                v[key] = 1
                for j, c in zip(col_keys, col):
                    v[j] = c
                denominator = lcm(c.denominator() for c in v)
                coeff = vector(ZZ, [c.numerator()*(denominator//c.denominator()) for c in v])
                ans = exact*coeff
                assert not any(ans[:nlow]) and any(ans[nlow:])
                out.write(repr((parity, [(cols, int(c)) for cols, c in zip(monomials, coeff) if c])) + "\n")
                lead = {term[k]: value for k, value in zip(terms[nlow:], ans[nlow:])}
                slopes = [s for s in SLOPES if sum(c*s[0]**i*s[1]**j for (i,j),c in lead.items())]
                print("exact kernel vector, coefficient bits", max(abs(c).nbits() for c in coeff),
                      "nonzero slopes at order", nu, slopes, flush=True)
                count += 1
    print("characteristic-zero kernel certified by matching modular upper bound:", count, flush=True)


def analyse(cover, degree, field, order, exact_lll=False, two_point=False, exact_witness=False):
    names, basis = monomial_basis(cover, degree)
    taylor = Taylor(field, order)
    grid = matrix(field, list(taylor.rows(taylor.coordinates(cover), basis))).T
    print("assembled jet matrix", grid.dimensions(), flush=True)
    pivots = grid.T.pivots()
    print("field", field, "dimension", len(basis), "rank", len(pivots), flush=True)
    counts = defaultdict(int)
    for p in pivots:
        counts[sum(taylor.term[p])] += 1
    print("pivot counts by degree:", dict(counts), flush=True)
    assert len(pivots) == len(basis)
    nu = max(counts)
    print("nu", nu, "kernel at nu, nu-1, nu-2",
          [sum(counts[d] for d in counts if d >= t) for t in (nu, nu-1, nu-2)], flush=True)
    if degree <= 2:
        restrictions(grid, taylor.term, pivots, degree, cover)
    if exact_witness:
        check_top_kernel(grid, taylor.term, basis, cover, nu)
    if field == QQ and exact_lll:
        integral = grid.change_ring(ZZ)
        scale = max(4 if cover else 1, 1)**degree
        for n in range(order):
            rows = integral.rows()[n*(n+1)//2:(n+1)*(n+2)//2]
            heights = [max(abs(c) for c in row).nbits() for row in rows if any(row)]
            print("row height", n, min(heights), sum(heights)/len(heights), max(heights),
                  "bits; scale at p", scale)
        for t in ((10, 11, 12, 13, 14) if cover else (8, 9, 10)):
            constraints = integral[:t*(t+1)//2]
            kernel = constraints.right_kernel_matrix(basis='computed')
            reduced = kernel.LLL(delta=0.99)
            f = min([row for row in reduced.rows() if any(row)], key=lambda row: row.norm(1))
            answer = integral*f
            actual = next(sum(exps) for exps, v in zip(taylor.term, answer) if v)
            assert all(i == 0 for i in answer[:t*(t+1)//2])
            print("LLL order requested / exact / l1", t, actual, f.norm(1))
            print("form", " + ".join(f"{c}*"+ "*".join(names[i] for i in col)
                                    for c,col in zip(f,basis) if c))
    if two_point:
        corners = [p for p in CELLS if all(p)]
        masks = sorted({
            tuple((x in flip) != (y in flip) for x, _, y in LINES)
            for n in (1, 2) for flip in combinations(corners, n)
        })
        _, _, _, _, _, coords = model(cover)
        for mask in masks:
            halves = [[], []]
            for k, columns in enumerate(basis):
                sign = sum(mask[line] for i in columns for line, _ in coords[i][2]) % 2
                halves[sign].append(k)
            pivots_by_half = [grid.matrix_from_columns(columns).T.pivots() for columns in halves]
            print("2-point cut", "".join(str(int(x)) for x in mask),
                  "rank", sum(map(len, pivots_by_half)),
                  "nu", max(sum(taylor.term[k]) for pp in pivots_by_half for k in pp), flush=True)


if __name__ == '__main__':
    cli = argparse.ArgumentParser()
    cli.add_argument('model', choices=['V', 'X'])
    cli.add_argument('degree', type=int)
    cli.add_argument('order', type=int)
    cli.add_argument('--prime', type=int)
    cli.add_argument('--lll', action='store_true')
    cli.add_argument('--two-point', action='store_true')
    cli.add_argument('--exact-witness', action='store_true')
    args = cli.parse_args()
    analyse(args.model == 'X', args.degree, GF(args.prime) if args.prime else QQ,
            args.order, args.lll, args.two_point, args.exact_witness)
