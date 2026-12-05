"""Exact coefficient certificates. No enumeration of centres or boards."""

from collections import defaultdict
from itertools import combinations
from math import comb, isqrt

from auxform import CELLS, jets, monomials, powers, dot, val


def orbit(degree, representative, swap_sign=1):
    r, s, positions = representative
    terms = {}
    for swap in range(2):
        for fx in (-1, 1):
            for fy in (-1, 1):
                points = [(fx * CELLS[i][0], fy * CELLS[i][1]) for i in positions]
                if swap:
                    points = [(j, i) for i, j in points]
                indices = tuple(sorted(CELLS.index(position) for position in points))
                term = (s, r, indices) if swap else (r, s, indices)
                sign = fx**r * fy**s * swap_sign**swap
                assert term not in terms or terms[term] == sign
                terms[term] = sign
    assert set(terms) <= set(monomials(degree))
    return terms


# Representatives in the documented nine-orbit order.
quadratic_reps = [(0, 0, t) for t in ((), (0,), (1,), (0, 1), (0, 2),
                                       (0, 4), (0, 7), (1, 3), (1, 6))]
cubic_reps = [
    (0, 0, ()), (0, 0, (0,)), (0, 1, (0,)), (0, 0, (1,)), (1, 0, (1,)),
    *[(0, 0, t) for t in ((0, 1), (0, 2), (0, 4), (0, 7), (1, 3), (1, 6),
                         (0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 1, 5),
                         (0, 1, 6), (0, 1, 7), (0, 2, 5), (0, 2, 6),
                         (0, 4, 6), (1, 3, 4))]
]


def make_form(degree, reps, coefficients, swap_sign=1):
    form = {}
    for rep, c in zip(reps, coefficients, strict=True):
        if c:
            for term, sign in orbit(degree, rep, swap_sign).items():
                assert term not in form
                form[term] = sign * c
    return form


Q = make_form(2, quadratic_reps, [-1560, 304, 256, 0, 97, -640, 756, 208, 854])
H = make_form(2, quadratic_reps, [2712, 1584, -1920, -448, 543, -128, -1204, -48, 1834])
R = make_form(2, quadratic_reps, [-5784, -80, 1792, 256, -47, -1664, 2740, 592, 1270])
J = make_form(2, quadratic_reps, [0, 0, 224, 16, 25, -96, 0, 0, -334], -1)
C = make_form(3, cubic_reps, [
    0, -9, 8, -14, 40, 8, 14, -32, 0, 16, 100, 29, 4, -36, -1, -5, 16, 3, -11, 4, 14
])


def taylor(form, degree, depth):
    # z/e = 1+2h/e. Expand each squarefree monomial in h.
    reduced = defaultdict(int)
    for (r, s, t), c in form.items():
        for k in range(len(t) + 1):
            for sub in combinations(t, k):
                reduced[r, s, sub] += 2**k * c
    vector = [reduced[m] for m in monomials(degree)]
    return {k: v for k, row in zip(powers(depth), jets(degree, depth))
            if (v := dot(row, vector))}


def axis_identity(form, axis):
    # On a vanishing axis, collapse to the two endpoint roots and e.
    # Reduce squared endpoints through z_±²/e²=1±4t.
    reduced = defaultdict(int)
    for (r, s, t), c in form.items():
        assert r == s == 0
        minus = sum(CELLS[i][axis] == -1 for i in t)
        plus = sum(CELLS[i][axis] == 1 for i in t)
        if max(minus, plus) == 2:
            reduced[0, 0, 0] += c
            reduced[0, 0, 1] += 4 * (plus - minus) // 2 * c
        else:
            reduced[minus, plus, 0] += c
    return all(v == 0 for v in reduced.values())


def dyadic_substituted(series, exponent, first, second):
    # x=4X, y=4Y. Substitute (X²,Y²) = (a+bU,c+dV).
    reduced = defaultdict(int)
    modulus = 2**exponent
    for (r, s), v in series.items():
        assert r % 2 == s % 2 == 0
        v = (v * 4**(r + s)) % modulus
        if not v:
            continue
        r, s = r // 2, s // 2
        for i in range(r + 1):
            for j in range(s + 1):
                reduced[i, j] += (
                    v * comb(r, i) * first[0]**(r - i) * first[1]**i
                    * comb(s, j) * second[0]**(s - j) * second[1]**j
                )
    return {k: v % modulus for k, v in reduced.items() if v % modulus}


def check_quadratics():
    js = {}
    for name, f, diagonal, cross in [
        ("Q", Q, 1638400, -1490944), ("H", H, 4341760, -17317888),
        ("R", R, 1966080, 5849088), ("J", J, -518144, 3784704),
    ]:
        cs = js[name] = taylor(f, 2, 22)
        assert all(axis_identity(f, i) for i in (0, 1))
        assert all(r % 2 == s % 2 == 0 and min(r, s) >= 2 for r, s in cs)
        assert min(map(sum, cs)) == 10
        lead = {k: c for k, c in cs.items() if sum(k) == 10}
        sign = -1 if name == "J" else 1
        assert lead == {(2, 8): diagonal, (4, 6): cross,
                        (6, 4): sign*cross, (8, 2): sign*diagonal}
    for v in (js["Q"], js["J"]):
        assert all(c % 3 == 0 for k, c in v.items() if sum(k) == 12)
    anti = js["J"]
    assert all(c % 2**12 == 0 for k, c in anti.items() if sum(k) in (12, 14))
    for label, exponent, a, b in [
        ("H", 40, (1, 8), (1, 8)),
        ("Q", 41, (4, 32), (1, 8)),
        ("Q", 42, (0, 64), (1, 8)),
        ("Q", 42, (0, 4), (0, 4)),
        ("R", 44, (16, 128), (1, 8)),
    ]:
        residue = dyadic_substituted(js[label], exponent, a, b)
        assert not residue, (label, exponent, residue)
    assert sum(map(abs, R.values())) == 39208
    return js


def check_cubic():
    cs = taylor(C, 3, 22)
    assert sum(map(abs, C.values())) == 1680
    assert {k: v for k, v in cs.items() if sum(k) <= 14} == {
        (4, 10): 20643840, (6, 8): -30965760,
        (8, 6): -30965760, (10, 4): 20643840,
    }
    assert all(min(k) >= 4 for k in cs if sum(k) <= 20)
    assert all(v % 3 == 0 for k, v in cs.items() if sum(k) == 16)
    assert all(val(v, 3) + i + 2*j >= 21 for (i, j), v in cs.items()
               if sum((i, j)) > 14)
    clipped = {(r, s): c for (r, s), c in cs.items() if 2*(r+s) + val(c) < 44}
    assert set(clipped) == {(6, 8), (8, 6)}
    assert all(2*sum(k) + val(c) == 43 for k, c in clipped.items())


if __name__ == "__main__":
    check_quadratics()
    check_cubic()
    N = 2**40 * 3**12
    denominator = 7441
    for p in (13, 17):
        squares = {i*i % p for i in range(1, p)}
        assert not any((1+t) % p in squares and (1-t) % p in squares for t in squares)
    assert 5 * 13 * 17 * 29 == 32045
    assert (2**41 * 3**12) * denominator > N * 7808
    assert (2**34 * 3**14) * denominator > N * 751
    assert (2**44 * 3**13) * denominator > N * 39208
    print("All coefficient certificates passed.")
    print("Universal floor using the two cited centre support results:", 32045)
    print("All-eight-primitive strict threshold squared:", f"{N}/{denominator}")
    print("All-eight-primitive root is at least:", isqrt(N // denominator) + 1)
