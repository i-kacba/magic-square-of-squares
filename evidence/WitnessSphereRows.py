
"""Exact conic and frame intersections for normalized rational root matrices."""

from fractions import Fraction
from itertools import product
from math import gcd, lcm
from sys import argv

from sympy import Poly, QQ, Symbol

e1 = (1, 0, 0)
e2 = (0, 1, 0)
e3 = (0, 0, 1)
x = Symbol("x")


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def cross(u, v):
    a, b, c = u
    d, e, f = v
    return (b*f-c*e, c*d-a*f, a*e-b*d)


def row(a, b, c, d):
    return tuple(Fraction(r, d) for r in (a, b, c))


def mix_ends(u, c, s, d):
    a, b, e = u
    return (abs((c*a-s*e)/d), b, abs((s*a+c*e)/d))


def reflect(u, d):
    return tuple(a-2*dot(u, d)*b/dot(d, d) for a, b in zip(u, d))


def infinity_seed():
    # The reflection fixes the middle row and sends e2 to the conic's [0:1].
    rows = (mix_ends(row(89, 23, 65, 65), 15, -8, 17), row(23, 65, 89, 65),
            mix_ends(row(23, 89, 65, 65), 35, 12, 37))
    axis_normal = (0, -rows[1][2], 1)
    return tuple(tuple(abs(a) for a in reflect(r, axis_normal)) for r in rows)


SEEDS = {
    "infinity": infinity_seed(),
    "bremner": (
        row(373, 289, 565, 425),
        row(1, 29, 41, 29),
        mix_ends(row(289, 527, 425, 425), 3, 4, 5),
    ),
    "balanced": (
        mix_ends(row(89, 23, 65, 65), 15, 8, 17),
        row(47, 65, 79, 65),
        mix_ends(row(23, 89, 65, 65), 5, 12, 13),
    ),
    "secants": (
        row(7, 5, 13, 9),
        row(23, 65, 89, 65),
        row(5, 1, 11, 7),
    ),
}


def signed(A, mask):
    return tuple(
        tuple(-v if i != 1 and j != 1 and mask & (1 << (2*(i//2)+j//2)) else v
              for j, v in enumerate(r))
        for i, r in enumerate(A)
    )


def conic(A, s, t):
    a, _, b = A[1]
    h = a*s+b*t
    d = s*s+t*t+h*h
    return (2*h*s, d-2*h*h, 2*h*t), d


def center_equation(A, s, t):
    u, d = conic(A, s, t)
    return sum(dot(r, u)**2 for r in A) - 3*d*d


def projective_zeros(equations):
    """Common rational roots, including the point [0:1]. None means all of P1."""
    common = Poly(0, x, domain=QQ)
    for equation in equations:
        common = common.gcd(Poly(equation(1, x), x, domain=QQ))
    if common.is_zero:
        return None, common
    points = [(1, Fraction(t)) for t in common.ground_roots()]
    if all(equation(0, 1) == 0 for equation in equations):
        points.append((0, 1))
    return points, common


def unit_vector(A, s, t):
    u, d = conic(A, Fraction(s), Fraction(t))
    return tuple(a/d for a in u)


def frame_at(u):
    if u == e2:
        return e1, e3
    d = tuple(a-b for a, b in zip(e2, u))
    v = tuple(a-2*d[0]*b/dot(d, d) for a, b in zip(e1, d))
    w = cross(v, u)
    assert dot(v, v) == dot(w, w) == 1 and dot(v, u) == dot(w, u) == dot(v, w) == 0
    return v, w


def frame(A, u, v, w, p, q):
    c, s, d = p*p-q*q, 2*p*q, p*p+q*q
    return tuple(
        (c*dot(r, v)+s*dot(r, w), d*dot(r, u), -s*dot(r, v)+c*dot(r, w))
        for r in A
    ), d


def squares_and_lines(B):
    grid = tuple(tuple(a*a for a in r) for r in B)
    lines = (*(sum(r) for r in grid), *(sum(column) for column in zip(*grid)),
             sum(grid[i][i] for i in range(3)), sum(grid[i][2-i] for i in range(3)))
    return grid, lines


def check_frame(A, u, name, mask):
    v, w = frame_at(u)

    def test(index):
        def difference(p, q):
            B, d = frame(A, u, v, w, p, q)
            return squares_and_lines(B)[1][index] - 3*d*d
        return difference

    left = test(3)
    diagonals = (test(6), test(7))
    frames, column_poly = projective_zeros((left,))
    full, common = projective_zeros((left, *diagonals))
    print(" direction", u, "left-zeros", frames, "left-poly", column_poly.as_expr(),
          "joint-poly", common.as_expr(), "joint-zeros", full, flush=True)
    if full is None:
        # All eight lines hold identically. A nonzero field or pairwise difference
        # can exclude at most four affine parameters.
        for i, j in product(range(3), repeat=2):
            for k, l in product(range(3), repeat=2):
                if (k, l) < (i, j):
                    continue
                B, _ = frame(A, u, v, w, 1, x)
                diff = B[i][j]**2 if (i, j) == (k, l) else B[i][j]**2-B[k][l]**2
                if Poly(diff, x).is_zero:
                    print(" forced zero or collision", (i, j), (k, l), flush=True)
                    return
        full = [(1, t) for t in range(4*(9+36)+1)]
    for p, q in set((frames or []) + full):
        B, d = frame(A, u, v, w, Fraction(p), Fraction(q))
        roots = tuple(tuple(a/d for a in r) for r in B)
        grid, lines = squares_and_lines(roots)
        values = {a for r in grid for a in r}
        if (p, q) in (frames or []):
            print("  frame", (p, q), "equal lines", lines.count(3), "sums", lines,
                  "distinct-positive", len(values) == 9 and min(values) > 0, "roots", roots,
                  flush=True)
        if lines == (3,)*8 and len(values) == 9 and min(values) > 0:
            den = lcm(*(r.denominator for rr in roots for r in rr))
            ints = tuple(tuple(int(r*den) for r in rr) for rr in roots)
            common_gcd = gcd(*(r for rr in ints for r in rr))
            ints = tuple(tuple(r//common_gcd for r in rr) for rr in ints)
            integer_grid, integer_lines = squares_and_lines(ints)
            assert all(a > 0 for rr in integer_grid for a in rr)
            assert len({a for rr in integer_grid for a in rr}) == 9
            assert len(set(integer_lines)) == 1
            print("FULL", name, mask, "matrix", integer_grid, "sums", integer_lines,
                  flush=True)
            raise SystemExit(90)


EXCLUDED = {Fraction(x) for x in ("24/25", "5544/7225", "120/169")}


def small_angles(bound):
    for m in range(2, bound+1):
        for n in range(1, m):
            if gcd(m, n) == 1 and (m+n) % 2:
                yield m*m-n*n, 2*m*n, m*m+n*n


def planted_controls():
    # The two opposite pairs are selected independently, one for the middle
    # row and one for the middle column. Join the remaining circles at the
    # exact first-column norm using a dictionary of lower-left squares.
    pairs = sorted({tuple(sorted((Fraction(abs(c-s), d), Fraction(c+s, d))))
                    for c, s, d in small_angles(8)
                    if abs(Fraction(c+s, d)**2-1) not in EXCLUDED})
    angles = [(1, 0, 1)] + [(c, sign*s, d) for c,s,d in small_angles(16)
                            for sign in (-1, 1)]
    found = {}
    raw = 0

    def completions(pair, b):
        return {r for c,s,d in angles for p in (pair,pair[::-1])
                for r in (mix_ends((p[0], b, p[1]), c, s, d),) if min(r) > 0}

    for low, high in pairs:
        top = completions((high, 1), low)
        bot = {r[0]**2: r for r in completions((low, 1), high)}
        for left, right in pairs:
            for a, b in ((left, right), (right, left)):
                for r in top:
                    s = bot.get(3-a*a-r[0]**2)
                    if s is None:
                        continue
                    raw += 1
                    A = r, (a, 1, b), s
                    grid, lines = squares_and_lines(A)
                    assert lines[:6] == (3,)*6
                    if min(v for row in grid for v in row) > 0 and len({v for row in grid for v in row}) == 9:
                        # Keep a canonical representative up to swapping outer rows
                        # and outer columns. Transposition is a distinct root orbit.
                        orbit = min(tuple(A[i][j] for i in ii for j in jj)
                                    for ii in ((0,1,2),(2,1,0)) for jj in ((0,1,2),(2,1,0)))
                        found[orbit] = A
    print("planted", "pairs", len(pairs), "angles", len(angles), "raw", raw,
          "distinct-orbits", len(found), flush=True)
    for i, key in enumerate(sorted(found)[:2]):
        name = f"planted-{i}"
        SEEDS[name] = found[key]
        run(name)


def run(name):
    seed = SEEDS[name]
    values = {a*a for r in seed for a in r}
    assert len({tuple(sorted(v*v for v in r)) for r in seed}) == 3
    assert all(dot(r, r) == 3 and min(r) > 0 and len(set(r)) == 3 for r in seed)
    assert abs(seed[1][0]**2 - 1) not in EXCLUDED
    print(name, "seed", seed, "distinct", len(values),
          "identity-lines", squares_and_lines(seed)[1], flush=True)
    for mask in range(16):
        A = signed(seed, mask)
        points, poly = projective_zeros((lambda s,t: center_equation(A,s,t),))
        print(" mask", mask, "poly", poly.as_expr(), "factors", poly.factor_list(),
              "projective-roots", points, flush=True)
        # Each chosen seed and sign was checked for an identically zero equation.
        if points is None:
            raise ValueError(f"{name}/{mask}: whole conic requires a separate analysis")
        candidates = sorted({unit_vector(A, s, t) for s, t in points})
        for u in candidates:
            assert dot(u, u) == dot(A[1], u) == 1
            assert sum(dot(r, u)**2 for r in A) == 3
            check_frame(A, u, name, mask)


if __name__ == "__main__":
    if argv[1] == "planted":
        planted_controls()
    else:
        run(argv[1])
