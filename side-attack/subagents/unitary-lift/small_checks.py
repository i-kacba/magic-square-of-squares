"""Small exact checks: congruences, the J=0 quartic, the Eisenstein double plane, tr[g1,g2]."""
import itertools
import numpy as np
import sympy as sp

# (i) local facts at 2 and 3 for a primitive square (brute force)
def sq_mod(n):
    return {x * x % n for x in range(n)}
for mod, name in ((9, 'mod 9'), (64, 'mod 64')):
    sq = sq_mod(mod)
    sols = [(m, a, b) for m in range(mod) for a in range(mod) for b in range(mod)
            if all((m + i * a + j * b) % mod in sq for i in (-1, 0, 1) for j in (-1, 0, 1))]
    p = 3 if mod == 9 else 2
    prim = [(m, a, b) for (m, a, b) in sols if m % p]          # m unit at p
    print(name, ': solutions', len(sols), ' with p not| m:', len(prim),
          ' residues of (a,b) mod', (3 if p == 3 else 8), ':',
          sorted({(a % (3 if p == 3 else 8), b % (3 if p == 3 else 8)) for (m, a, b) in prim}))
    if p == 3:
        print('   p | m solutions all have 3 | a,b (so 9 | every entry, imprimitive):',
              all(a % 3 == 0 and b % 3 == 0 for (m, a, b) in sols if m % 3 == 0))
    else:
        print('   m even solutions have a,b even (then 4 | all entries):',
              all(a % 2 == 0 and b % 2 == 0 for (m, a, b) in sols if m % 2 == 0))

# (ii) the quartic J = 0 and the double plane 3 w^2 = J
m, a, b, w, lam = sp.symbols('m a b w lam')
J = 3 * m**4 - 6 * (a**2 + b**2) * m**2 - (a**2 - b**2)**2
print('J = 3(m^2-a^2-b^2)^2 - 4(a^4+a^2b^2+b^4):',
      sp.expand(J - 3 * (m**2 - a**2 - b**2)**2 + 4 * (a**4 + a**2 * b**2 + b**4)) == 0)
grad = [sp.diff(J, v) for v in (m, a, b)]
sing = sp.solve(grad + [J], [m, a, b], dict=True)
print('singular points of J=0 (projective, parametrised):', sing)
# conic bundle on W: fibre over lam
conic = sp.expand(3 * lam * (2 * (m**2 - a**2 - b**2) - lam * (a**2 + a * b + b**2)) - 4 * (a**2 - a * b + b**2))
wexpr = m**2 - a**2 - b**2 - lam * (a**2 + a * b + b**2)
res = sp.expand(3 * wexpr**2 - J)
# on the conic, 3 w^2 - J must vanish: reduce using m^2 from the conic
m2 = sp.solve(conic, m**2)[0]
print('conic bundle: 3w^2 = J on {conic=0}, w = m^2-a^2-b^2-lam(a^2+ab+b^2):',
      sp.simplify(res.subs(m**2, m2).subs(m**4, m2**2)) == 0)

# (iii) commutator trace for generic real (alpha, beta)
om = np.exp(2j * np.pi / 3)
g1 = np.diag([om, 1, om.conjugate()])
rng = np.random.default_rng(1)
worst = 0
for _ in range(200):
    al, be = rng.uniform(-0.6, 0.6, 2)
    Jn = 3 - 6 * (al**2 + be**2) - (al**2 - be**2)**2
    if Jn <= 0.01 or abs(al) + abs(be) >= 0.99:
        continue
    X = np.sqrt(np.array([[1 + al, 1 - al - be, 1 + be], [1 - al + be, 1, 1 + al - be], [1 - be, 1 + al + be, 1 - al]]))
    c = 1 / (2 * X[0, 0] * X[0, 1] * X[0, 2] * X[1, 0] * X[2, 0])
    v = {1: X[2, 0], 2: -X[1, 0]}
    u = {1: X[0, 2], 2: -X[0, 1]}
    Y = X.astype(complex)
    for i in (1, 2):
        for j in (1, 2):
            jp = 3 - j
            A = (X[0, jp]**2 * X[i, jp]**2 - X[0, 0]**2 * X[i, 0]**2 - X[0, j]**2 * X[i, j]**2) / (2 * X[0, 0] * X[i, 0] * X[0, j])
            Y[i, j] = A + 1j * np.sqrt(Jn) * c * v[i] * u[j]
    U = Y / np.sqrt(3)
    g2 = U @ g1 @ U.conj().T
    tr = np.trace(g1 @ g2 @ g1.conj().T @ g2.conj().T)
    worst = max(worst, abs(U @ U.conj().T - np.eye(3)).max(),
                abs(tr.real + 1.5 * (1 - al**2 - be**2)), abs(abs(tr.imag) - 1.5 * np.sqrt(Jn)),
                abs(np.trace(g1 @ g2) + 1j * np.sqrt(3) * al), abs(np.trace(g1 @ g2.conj().T) + 1j * np.sqrt(3) * be))
print('tr[g1,g2] = -(3/2)(1-al^2-be^2) -+ (3/2) i sqrt(J)/m^2 ; max abs error over random real points:', worst)
