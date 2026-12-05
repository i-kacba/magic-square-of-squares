"""Field-free form of the lift: replace a + b*sqrt(-J) by the 2x2 block [[a,-J b],[b,a]].
The 6x6 rational matrix is a symplectic similitude (multiplier S) for the standard form,
its 2x2 block determinants are x_ij^2, and it commutes with I_J = diag([[0,-J],[1,0]] x3).
Works for either sign of J (exact rational arithmetic)."""
from fractions import Fraction as Fr
from math import isqrt
from semimagic import J_of


def lift_blocks(X, S):
    J = J_of(X)
    c = Fr(1, 2 * X[0][0] * X[0][1] * X[0][2] * X[1][0] * X[2][0])
    v = {1: X[2][0], 2: -X[1][0]}
    u = {1: X[0][2], 2: -X[0][1]}
    re = [[Fr(X[i][j]) for j in range(3)] for i in range(3)]
    im = [[Fr(0)] * 3 for _ in range(3)]
    for i in (1, 2):
        for j in (1, 2):
            jp = 3 - j
            re[i][j] = Fr(X[0][jp]**2 * X[i][jp]**2 - X[0][0]**2 * X[i][0]**2 - X[0][j]**2 * X[i][j]**2,
                          2 * X[0][0] * X[i][0] * X[0][j])
            im[i][j] = c * v[i] * u[j]
    M = [[Fr(0)] * 6 for _ in range(6)]
    for i in range(3):
        for j in range(3):
            a, b = re[i][j], im[i][j]
            M[2 * i][2 * j], M[2 * i][2 * j + 1] = a, -J * b
            M[2 * i + 1][2 * j], M[2 * i + 1][2 * j + 1] = b, a
    return J, M


def mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def T(A):
    return [list(r) for r in zip(*A)]


Om = [[Fr(0)] * 6 for _ in range(6)]
for i in range(3):
    Om[2 * i][2 * i + 1], Om[2 * i + 1][2 * i] = Fr(1), Fr(-1)

tests = {
    'degenerate (17,25,31), J>0': (3 * 625, [[25, 17, 31], [31, 25, 17], [17, 31, 25]]),
    'degenerate (1,5,7), J<0': (75, [[5, 1, 7], [7, 5, 1], [1, 7, 5]]),
    'semi-magic S=5691, J>0': (5691, [[11, 23, 71], [43, 59, 19], [61, 41, 17]]),
    'semi-magic S=7329, J<0': (7329, [[2, 43, 74], [59, 58, 22], [62, 46, 37]]),
}
for name, (S, X) in tests.items():
    J, M = lift_blocks(X, S)
    lhs = mul(mul(T(M), Om), M)
    sympl = all(lhs[i][j] == S * Om[i][j] for i in range(6) for j in range(6))
    dets = [[M[2 * i][2 * j] * M[2 * i + 1][2 * j + 1] - M[2 * i][2 * j + 1] * M[2 * i + 1][2 * j] for j in range(3)] for i in range(3)]
    okdet = all(dets[i][j] == X[i][j] ** 2 for i in range(3) for j in range(3))
    IJ = [[Fr(0)] * 6 for _ in range(6)]
    for i in range(3):
        IJ[2 * i][2 * i + 1], IJ[2 * i + 1][2 * i] = Fr(-J), Fr(1)
    comm = mul(M, IJ) == mul(IJ, M)
    print(f'{name}: J={J}  M^T Om M = S Om: {sympl}; block dets = x_ij^2: {okdet}; commutes with I_J: {comm}')
