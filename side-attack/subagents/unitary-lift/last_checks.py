"""Two derived claims: det(Re Y)^2 formula (exact) and Y = col1*row1/x11 mod p^{2v} at one prime above p | e."""
from fractions import Fraction as Fr
from semimagic import J_of, legendre
from experiments import hensel_sqrt, val, Jmagic

# det(Re Y)^2 = S^2 (S - J (x12^2+x13^2)^2 c^2), exact on rational examples
for S, X in ((1875, [[25, 17, 31], [31, 25, 17], [17, 31, 25]]), (5691, [[11, 23, 71], [43, 59, 19], [61, 41, 17]]),
             (7329, [[2, 43, 74], [59, 58, 22], [62, 46, 37]])):
    J = J_of(X)
    c = Fr(1, 2 * X[0][0] * X[0][1] * X[0][2] * X[1][0] * X[2][0])
    A = [[Fr(v) for v in r] for r in X]
    for i in (1, 2):
        for j in (1, 2):
            jp = 3 - j
            A[i][j] = Fr(X[0][jp]**2 * X[i][jp]**2 - X[0][0]**2 * X[i][0]**2 - X[0][j]**2 * X[i][j]**2, 2 * X[0][0] * X[i][0] * X[0][j])
    det = (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
           + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))
    print('S=%d: det(Re Y)^2 formula holds:' % S, det**2 == S**2 * (S - J * (X[0][1]**2 + X[0][2]**2)**2 * c**2))

# rank-one congruence at the prime above p | e where Y22 is a unit
N = 60
for p, v, a, b in ((29, 1, 7, 16), (29, 2, 7, 16), (41, 3, 10, 33)):
    mod = p**N
    e = p**v * 3
    m = e * e
    ent = [[m + a, m - a - b, m + b], [m - a + b, m, m + a - b], [m - b, m + a + b, m - a]]
    X = [[e if z == m else hensel_sqrt(z, p, N) for z in r] for r in ent]
    J = Jmagic(m, a, b)
    w0 = hensel_sqrt(-J, p, N)
    for w in (w0, mod - w0):
        inv = lambda z: pow(z, -1, mod)
        c = inv(2 * X[0][0] * X[0][1] * X[0][2] * X[1][0] * X[2][0])
        vv = {1: X[2][0], 2: -X[1][0]}
        uu = {1: X[0][2], 2: -X[0][1]}
        Y = [[X[i][j] for j in range(3)] for i in range(3)]
        for i in (1, 2):
            for j in (1, 2):
                jp = 3 - j
                A = (X[0][jp]**2 * X[i][jp]**2 - X[0][0]**2 * X[i][0]**2 - X[0][j]**2 * X[i][j]**2) * inv(2 * X[0][0] * X[i][0] * X[0][j])
                Y[i][j] = (A + w * c * vv[i] * uu[j]) % mod
        if val(Y[1][1], p, N) == 0:
            k = min(val(Y[i][j] * X[0][0] - X[i][0] * X[0][j], p, N) for i in range(3) for j in range(3))
            print(f'p={p} v={v}: min valuation of x11*Y - col1*row1 at the unit prime = {k} (claim: >= 2v = {2*v})')
