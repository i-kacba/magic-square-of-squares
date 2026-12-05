"""Common definitions for the content-twist census.

Index array: cell (i,j) in {-1,0,1}^2 carries the value m + i*a + j*b (a = S, b = D).
The eight progressions are the index rows, index columns, diagonal and antidiagonal;
the midpoint is the middle cell of each triple.  Line order:
  0 row i=-1, 1 row i=0, 2 row i=1, 3 col j=-1, 4 col j=0, 5 col j=1, 6 diag, 7 anti.
Physical meaning (Manuscript eq. grid): index row 0 = physical antidiagonal, index col 0 =
physical main diagonal, index diag = physical middle column, index anti = physical middle
row, outer index rows/cols = the progressions centred at the physical corners m+-a, m+-b.

The cover X -> V is given by z_L^2 = g_L g_0 /(tau_L tau_0) with g_L = 2w+x+y (h_L = 2w-x-y
where g_L = 0; g_L h_L = (x-y)^2).  A point lies on the twist whose class vector is
(class of g_L)_L in (K*/K*^2)^8 modulo the diagonal.
"""
from itertools import product
from math import gcd, isqrt

CELLS = [(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1)]
LINES = []
for _i in (-1, 0, 1):
    LINES.append(((_i, -1), (_i, 0), (_i, 1)))
for _j in (-1, 0, 1):
    LINES.append(((-1, _j), (0, _j), (1, _j)))
LINES.append(((-1, -1), (0, 0), (1, 1)))
LINES.append(((-1, 1), (0, 0), (1, -1)))
LNAME = ["row-1", "row0", "row+1", "col-1", "col0", "col+1", "diag", "anti"]
L0 = 1
CENTRAL = {1, 4}        # index row 0 / col 0 (physical diagonals), midpoint = centre
DIAGS = {6, 7}          # physical middle column / middle row, midpoint = centre
OUTER = {0, 2, 3, 5}    # midpoint = a physical corner
PARALLEL = [{0, 1, 2}, {3, 4, 5}, {6}, {7}]


def value(m, a, b, c):
    return m + c[0] * a + c[1] * b


def sqfree(n):
    """Signed squarefree part of a nonzero integer."""
    assert n != 0
    s = -1 if n < 0 else 1
    n = abs(n)
    out = 1
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            if e % 2:
                out *= p
        p += 1 if p == 2 else 2
    return s * out * n


def g_class_int(r, L):
    """Squarefree class of g_L (or h_L when g_L=0) for an integer root dict r."""
    x, w, y = (r[c] for c in LINES[L])
    g = 2 * w + x + y
    if g == 0:
        g = 2 * w - x - y
    if g == 0:
        return None  # triple point (node)
    return sqfree(g)


def class_vector_int(r):
    cs = [g_class_int(r, L) for L in range(8)]
    if None in cs:
        return None
    return normalize(cs)


def normalize(cs):
    """Classes modulo the diagonal: divide by the class of line L0 (squarefree product)."""
    c0 = cs[L0]
    return tuple(sqfree(c * c0) for c in cs)


def board_class_vector(d, eps):
    """Twist class of a positive board with squarefree line contents d[L] and dyadic bits eps[L]."""
    return normalize([d[L] * (2 if eps[L] else 1) for L in range(8)])


def is_square(n):
    return n >= 0 and isqrt(n) ** 2 == n


# sign-shift subgroup S: flipping the sign of the root in cell c multiplies the class of
# g_L by 2 for every line having c as an endpoint and by -1 for every line having c as
# its midpoint (identities g(2w+x-y) = 2(w+x)^2 and g h = (x-y)^2 on the cone).
def shift_of_cell(c):
    v = [1] * 8
    for L, (x, w, y) in enumerate(LINES):
        if c == x or c == y:
            v[L] *= 2
        elif c == w:
            v[L] *= -1
    return v


def mulvec(u, v):
    return tuple(sqfree(a * b) for a, b in zip(u, v))


def S_group():
    gens = [normalize(shift_of_cell(c)) for c in CELLS]
    grp = {tuple([1] * 8)}
    for g in gens:
        grp |= {mulvec(h, g) for h in grp}
    return grp
