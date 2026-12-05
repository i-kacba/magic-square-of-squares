"""Exact checks of the dictionary and of the position of the magic plane in the Igusa/trope stratification.

1. D(lucas(m,a,b)) == -J(m,a,b) as polynomials;  controls (K = Q(sqrt17, sqrt321), Bremner).
2. Magic plane in hexahedral coordinates y = (-m-a, -m, -m+a, m+b, m, m-b):
   ten trope sums are -S and minus the nine entries; D = sigma_2^2 - 4 sigma_4.
3. For every prime 5 <= p <= 43: every point of the magic plane P^2(F_p) is classified by
   (number of vanishing tropes, D = 0?, on one of the 15 singular lines?, one of the 15 special points?).
4. The lift V o Cof(V) = lam A over Q(sqrt D) and association = Galois conjugation, on the controls.
"""
import sys
from fractions import Fraction as Fr
from itertools import combinations, permutations
from lib import *

sys.path.insert(0, '.')
import sympy as sp

m, a, b = sp.symbols('m a b')
A = lucas(m, a, b)
print('1. D(lucas) + J == 0 :', sp.expand(D_of(A) + J_magic(m, a, b)) == 0)

y = [-m - a, -m, -m + a, m + b, m, m - b]
e = lambda k: sum(sp.Mul(*c) for c in combinations(y, k))
print('2. sigma_2^2 - 4 sigma_4 == D :', sp.expand(e(2) ** 2 - 4 * e(4) - D_of(A)) == 0, ' sum y =', sp.expand(sum(y)))
trip_sums = sorted(str(sp.expand(-(y[i] + y[j] + y[k]))) for i, j, k in combinations(range(6), 3)
                   if len({i, j, k} & {0, 1, 2}) >= 2)
target = sorted([str(sp.expand(3 * m))] + [str(sp.expand(v)) for r in A for v in r])
print('   ten triple sums == {S} + nine entries :', trip_sums == target)

# controls
ctrl = [[529, 17, 729], [625, 425, 225], [121, 833, 321]]
print('   control K: semimagic', is_semimagic(ctrl), 'diagonals', ctrl[0][0] + ctrl[1][1] + ctrl[2][2], ctrl[0][2] + ctrl[1][1] + ctrl[2][0])
mm, bb, aa = 425, 425 - 529, 425 - 729
assert lucas(mm, aa, bb) == ctrl
Jc = J_magic(mm, aa, bb)
print('   control K: (m,a,b) =', (mm, aa, bb), ' J =', Jc, factor(Jc), ' D_of == -J:', D_of(ctrl) == -Jc)
# Bremner: m = 425^2, m+a = 373^2, m+b = 565^2
mB = 425 ** 2; aB = 373 ** 2 - mB; bB = 565 ** 2 - mB
LB = lucas(mB, aB, bB)
sq = [v for r in LB for v in r if v > 0 and isqrt(v) ** 2 == v]
JB = J_magic(mB, aB, bB)
print('   Bremner: squares among entries:', len(sq), ' J =', JB, factor(JB))


def classify(yv, p):
    """strata of a point y in F_p^6 (sum 0)."""
    trop = [(yv[0] + yv[i] + yv[j]) % p for i, j in combinations(range(1, 6), 2)]
    nz = sum(1 for t in trop if t == 0)
    s2 = sum(yv[i] * yv[j] for i, j in combinations(range(6), 2)) % p
    s4 = sum(yv[i] * yv[j] * yv[k] * yv[l] for i, j, k, l in combinations(range(6), 4)) % p
    Dz = (s2 * s2 - 4 * s4) % p == 0
    # singular line: a perfect matching with equal values on each pair
    line = False
    idx = list(range(6))
    for perm in permutations(idx):
        if perm[0] < perm[1] and perm[2] < perm[3] and perm[4] < perm[5] and perm[0] < perm[2] < perm[4]:
            if all((yv[perm[2 * t]] - yv[perm[2 * t + 1]]) % p == 0 for t in range(3)):
                line = True
    vals = sorted(v % p for v in yv)
    cnt = sorted(vals.count(v) for v in set(vals))
    special = cnt == [2, 4]
    return nz, Dz, line, special


print('3. strata of the magic plane over F_p (points up to scaling):')
for p in [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]:
    stats = {}
    onlines = set()
    for mv in range(p):
        for av in range(p):
            for bv in range(p):
                if (mv, av, bv) == (0, 0, 0):
                    continue
                # normalise projectively
                first = next(v for v in (mv, av, bv) if v)
                if first != 1:
                    continue
                yv = [(-mv - av) % p, (-mv) % p, (-mv + av) % p, (mv + bv) % p, mv % p, (mv - bv) % p]
                c = classify(yv, p)
                stats[c] = stats.get(c, 0) + 1
                if c[2]:
                    onlines.add((mv, av, bv))
                if c[3]:
                    print('   special point hit at', (mv, av, bv))
    summary = {k: v for k, v in sorted(stats.items()) if k[0] >= 2 or k[2] or k[3]}
    print(f'   p={p}: on singular lines: {sorted(onlines)};  (tropes=0, D=0, line, special): count  {summary}')

# 4. the lift on the K-control and on a semi-magic square of squares
print('4. lift and association:')
for name, Asq in [('control K', ctrl), ('semi-magic [[11,23,71],[43,59,19],[61,41,17]]',
                                         [[v * v for v in r] for r in [[11, 23, 71], [43, 59, 19], [61, 41, 17]]])]:
    K, V, lam = lift(Asq, +1)
    K2, V2, lam2 = lift(Asq, -1)
    # conjugate of V equals V2
    conj_ok = all(V[i][j].conj() == V2[i][j] for i in range(3) for j in range(3))
    # association: [I | V] -> [I | V^{-T}] up to row/column scaling, i.e. Cof(V) normalised to first row/col 1
    C = cof(V)
    Cn = [[C[i][j] * C[0][0] / (C[i][0] * C[0][j]) for j in range(3)] for i in range(3)]
    assoc_ok = all(Cn[i][j] == V2[i][j] for i in range(3) for j in range(3))
    print(f'   {name}: D = {K.D}; conj(V) is the other lift: {conj_ok}; normalised Cof(V) (association) is the other lift: {assoc_ok}')
