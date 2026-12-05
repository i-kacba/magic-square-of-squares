"""Exact (symbolic) verification of the unitary-lift identities.

Setting: a 3x3 "semi-magic square of squares" with entries x_ij^2 and common
row/column sum S (no diagonal conditions yet).  Free generators:
x11,x12,x21,x22,S.  Dependent roots x13,x23,x31,x32,x33 and w = sqrt(-J)
are symbols reduced modulo their defining quadratic relations, so every
check below is an identity in the coordinate ring of the surface.
The magic case is the specialisation S = 3e^2, x22 = e, x_ij^2 = m+ia+jb.

Run:  ./venv/bin/python verify_identities.py
"""
import itertools
import sympy as sp

x11, x12, x21, x22, S = sp.symbols('x11 x12 x21 x22 S')
x13, x23, x31, x32, x33, w = sp.symbols('x13 x23 x31 x32 x33 w')
X = sp.Matrix([[x11, x12, x13], [x21, x22, x23], [x31, x32, x33]])

SQ = {  # squares of the dependent roots
    x13: S - x11**2 - x12**2,
    x23: S - x21**2 - x22**2,
    x31: S - x11**2 - x21**2,
    x32: S - x12**2 - x22**2,
    x33: x11**2 + x12**2 + x21**2 + x22**2 - S,
}


def sqv(i, j):
    """x_ij^2 as a polynomial in the free generators."""
    v = X[i, j]
    return SQ.get(v, v**2)


def heron(i, k, rows=True):
    s2 = [sqv(i, j) * sqv(k, j) if rows else sqv(j, i) * sqv(j, k) for j in range(3)]
    return sp.expand(2 * (s2[0] * s2[1] + s2[1] * s2[2] + s2[2] * s2[0]) - sum(t**2 for t in s2))


J = heron(0, 1)
SQ[w] = -J
DEP = [x13, x23, x31, x32, x33, w]


def nf(expr):
    """Normal form modulo the relations (dependent symbols to degree <= 1)."""
    num, den = sp.fraction(sp.together(expr))
    p = sp.Poly(sp.expand(num), *DEP)
    out = 0
    for mon, c in p.terms():
        t = c
        for g, e in zip(DEP, mon):
            t *= SQ[g] ** (e // 2) * g ** (e % 2)
        out += t
    return sp.expand(out)


def is_zero(expr):
    return nf(expr) == 0


ok = True


def check(name, cond):
    global ok
    ok &= bool(cond)
    print(('PASS ' if cond else 'FAIL ') + name)


# (1) equality of the six areas -------------------------------------------
pairs = [(0, 1), (0, 2), (1, 2)]
check('six Heron expressions coincide (3 row pairs, 3 column pairs)',
      all(sp.expand(heron(i, k, r) - J) == 0 for (i, k) in pairs for r in (True, False)))

# (2) nine rectangle identities  J = 4R1^2R2^2 - (R1^2+R2^2-S x_c^2)^2 -------
def rect(ci, cj):
    r = [i for i in range(3) if i != ci]
    c = [j for j in range(3) if j != cj]
    return (r[0], c[0]), (r[1], c[1]), (r[0], c[1]), (r[1], c[0])

good = True
for ci, cj in itertools.product(range(3), repeat=2):
    p, q, r, s = rect(ci, cj)
    R1sq = sqv(*p) * sqv(*q)
    R2sq = sqv(*r) * sqv(*s)
    good &= sp.expand(4 * R1sq * R2sq - (R1sq + R2sq - S * sqv(ci, cj))**2 - J) == 0
check('nine rectangle identities J = ((R1+R2)^2 - S x_c^2)(S x_c^2 - (R1-R2)^2)', good)

# (3) six generalised diagonals: X_pi^2 + J = 4 S D_pi^2 ---------------------
good = True
indep = True
Xpi = {}
for perm in itertools.permutations(range(3)):
    cells = [(i, perm[i]) for i in range(3)]
    Dsq = sp.Mul(*[sqv(*c) for c in cells])
    vals = []
    for c in cells:
        others = [d for d in cells if d != c]
        p, q, r, s = rect(*c)
        if {p, q} != set(others):          # odd permutation: pi uses the other diagonal
            p, q, r, s = r, s, p, q
        assert {p, q} == set(others)
        vals.append(sp.expand(S * sqv(*c) + sqv(*p) * sqv(*q) - sqv(*r) * sqv(*s)))
    indep &= all(sp.expand(v - vals[0]) == 0 for v in vals)
    Xpi[perm] = vals[0]
    good &= sp.expand(vals[0]**2 + J - 4 * S * Dsq) == 0
check('X_pi := S x_c^2 + R1^2 - R2^2 does not depend on the cell c in pi', indep)
check('six identities X_pi^2 + J = 4 S D_pi^2  (D_pi = product of roots on pi)', good)

# (4) explicit dephased lift Y = A + w c v u^T -------------------------------
c = 1 / (2 * x11 * x12 * x13 * x21 * x31)
v = {1: x31, 2: -x21}
u = {1: x13, 2: -x12}
Y = sp.zeros(3, 3)
for j in range(3):
    Y[0, j] = X[0, j]
    Y[j, 0] = X[j, 0]
for i in (1, 2):
    for j in (1, 2):
        jp = 3 - j
        A = (X[0, jp]**2 * X[i, jp]**2 - x11**2 * X[i, 0]**2 - X[0, j]**2 * X[i, j]**2) / (2 * x11 * X[i, 0] * X[0, j])
        Y[i, j] = A + w * c * v[i] * u[j]
Ystar = Y.T.subs(w, -w)
P = Y * Ystar
Q = Ystar * Y
check('Y Y* = S I', all(is_zero(P[i, j] - (S if i == j else 0)) for i in range(3) for j in range(3)))
check('Y* Y = S I', all(is_zero(Q[i, j] - (S if i == j else 0)) for i in range(3) for j in range(3)))
check('N(Y_ij) = x_ij^2 for all nine entries',
      all(is_zero(Y[i, j] * Y[i, j].subs(w, -w) - X[i, j]**2) for i in range(3) for j in range(3)))

# (5) determinant -------------------------------------------------------------
detY = Y.det()
check('N(det Y) = S^3', is_zero(detY * detY.subs(w, -w) - S**3))
delta = detY / S
re_delta = sp.together((delta + delta.subs(w, -w)) / 2)
im_delta = sp.together((delta - delta.subs(w, -w)) / (2 * w))
check('Im(delta) = -+(S - x11^2) c   (delta = det Y / S, N(delta) = S)',
      is_zero(im_delta**2 - ((S - x11**2) * c)**2))
check('cofactor: Y22 Y33 - Y23 Y32 = delta x11',
      is_zero(Y[1, 1] * Y[2, 2] - Y[1, 2] * Y[2, 1] - delta * x11))
check('S = Re(delta)^2 + J (S-x11^2)^2 c^2', is_zero(re_delta**2 + J * ((S - x11**2) * c)**2 - S))

# (6) magic specialisation ------------------------------------------------------
m, a, b, e = sp.symbols('m a b e')
magic = {S: 3 * m}
Jm = sp.expand(J.subs({x11: sp.sqrt(m + a), x12: sp.sqrt(m - a - b), x21: sp.sqrt(m - a + b), x22: sp.sqrt(m), S: 3 * m}))
check('magic: J = 3m^4 - 6(a^2+b^2)m^2 - (a^2-b^2)^2',
      sp.expand(Jm - (3 * m**4 - 6 * (a**2 + b**2) * m**2 - (a**2 - b**2)**2)) == 0)
check('magic: J = 4(m^2-a^2)(m^2-b^2) - (m^2+a^2+b^2)^2',
      sp.expand(Jm - (4 * (m**2 - a**2) * (m**2 - b**2) - (m**2 + a**2 + b**2)**2)) == 0)
check('magic: J = 12 m^2 (m^2-a^2) - (3m^2+b^2-a^2)^2  (needs no square at all)',
      sp.expand(Jm - (12 * m**2 * (m**2 - a**2) - (3 * m**2 + b**2 - a**2)**2)) == 0)
sub = {x11: sp.sqrt(m + a), x12: sp.sqrt(m - a - b), x21: sp.sqrt(m - a + b), x22: sp.sqrt(m), S: 3 * m}
names = {(0, 1, 2): 'main diagonal', (2, 1, 0): 'anti-diagonal'}
print('  X_pi in magic coordinates (cells of pi -> X_pi):')
for perm, val in Xpi.items():
    cells = [(i + 1, perm[i] + 1) for i in range(3)]
    print('   ', cells, sp.factor(sp.expand(val.subs(sub))))

# (7) character-variety form of the magic conditions ---------------------------
om = sp.Rational(-1, 2) + sp.sqrt(3) * sp.I / 2
zeta = [om, 1, om**2]
Bm = sp.Matrix(3, 3, lambda i, j: (m + [1, -1, 0][0] * 0) * 0)  # placeholder
ent = [[m + a, m - a - b, m + b], [m - a + b, m, m + a - b], [m - b, m + a + b, m - a]]
t1 = sp.simplify(sum(zeta[i] * zeta[j] * ent[i][j] for i in range(3) for j in range(3)) / (3 * m))
t2 = sp.simplify(sum(zeta[i] / zeta[j] * ent[i][j] for i in range(3) for j in range(3)) / (3 * m))
check('tr(g1 g2) = -i sqrt3 a/m', sp.simplify(t1 + sp.I * sp.sqrt(3) * a / m) == 0)
check('tr(g1 g2^-1) = -i sqrt3 b/m', sp.simplify(t2 + sp.I * sp.sqrt(3) * b / m) == 0)

print('ALL PASS' if ok else 'SOME FAILED')
