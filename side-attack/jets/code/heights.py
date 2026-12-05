#!/usr/bin/env python3
"""Exact rational Taylor coefficients (in u=a/m, v=b/m) of the coordinates at p,
to measure the height growth of the jet conditions (input of the Siegel estimate).
Reports, per order t, log2 of the lcm of denominators and of the max |coefficient|,
for: roots, u_L u_M, u_L v_M, v_L v_M (all pairs), and for random degree-2 products.
"""
from fractions import Fraction as Fr
from math import log2, lcm
import sys, random

N = int(sys.argv[1]) if len(sys.argv) > 1 else 30


def zero():
    return [[Fr(0)] * (N + 1 - a) for a in range(N + 1)]  # c[a][b], a+b<=N


def mul(A, B):
    C = zero()
    for a1 in range(N + 1):
        for b1 in range(N + 1 - a1):
            x = A[a1][b1]
            if not x:
                continue
            for a2 in range(N + 1 - a1 - b1):
                row = B[a2]
                Ca = C[a1 + a2]
                for b2 in range(N + 1 - a1 - b1 - a2):
                    y = row[b2]
                    if y:
                        Ca[b1 + b2] += x * y
    return C


def add(A, B, ca=1, cb=1):
    return [[ca * A[a][b] + cb * B[a][b] for b in range(N + 1 - a)] for a in range(N + 1)]


def sqrt1(F):  # F[0][0]=1, Newton-free recurrence by total degree
    S = zero(); S[0][0] = Fr(1)
    # S^2 = F ; solve degree by degree: 2 S_t = F_t - sum_{0<k<t} S_k S_{t-k}
    for t in range(1, N + 1):
        acc = {}
        for a1 in range(t + 1):
            for b1 in range(t + 1 - a1):
                k = a1 + b1
                if k == 0 or k == t:
                    continue
                x = S[a1][b1]
                if not x:
                    continue
                for a2 in range(t - k + 1):
                    b2 = t - k - a2
                    y = S[a2][b2]
                    if y:
                        acc[(a1 + a2, b1 + b2)] = acc.get((a1 + a2, b1 + b2), 0) + x * y
        for a in range(t + 1):
            b = t - a
            S[a][b] = (F[a][b] - acc.get((a, b), 0)) / 2
    return S


def inv(U):  # U[0][0] != 0
    Q = zero(); u0 = U[0][0]; Q[0][0] = 1 / u0
    for t in range(1, N + 1):
        for a in range(t + 1):
            b = t - a
            s = Fr(0)
            for a1 in range(a + 1):
                for b1 in range(b + 1):
                    if a1 + b1 == 0:
                        continue
                    x = U[a1][b1]
                    if x:
                        s += x * Q[a - a1][b - b1]
            Q[a][b] = -s / u0
    return Q


def root(i, j):
    F = zero(); F[0][0] = Fr(1)
    if N >= 1:
        F[1][0] = Fr(i); F[0][1] = Fr(j)
    return sqrt1(F)


R = {(i, j): root(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1)}
lines = {}
for j in (-1, 0, 1):
    lines[f"r{j}"] = ((0, j), (-1, j), (1, j))
for i in (-1, 0, 1):
    lines[f"c{i}"] = ((i, 0), (i, -1), (i, 1))
lines["d1"] = ((0, 0), (-1, -1), (1, 1)); lines["d2"] = ((0, 0), (-1, 1), (1, -1))
UU, VV = {}, {}
for L, (w, x, y) in lines.items():
    g = add(add(R[w], R[w]), add(R[x], R[y]))
    g4 = [[c / 4 for c in row] for row in g]
    s = sqrt1(g4)
    UU[L] = [[2 * c for c in row] for row in s]
    b = add(R[x], R[y], 1, -1)
    VV[L] = mul(b, inv(UU[L]))


def report(name, S):
    out = []
    for t in range(N + 1):
        cs = [S[a][t - a] for a in range(t + 1)]
        den = 1
        for c in cs:
            den = lcm(den, c.denominator)
        mx = max(abs(c) for c in cs)
        hnum = max(abs(c.numerator) * (den // c.denominator) for c in cs)  # integer row height
        out.append((t, log2(den), (log2(mx) if mx else float('-inf')), (log2(hnum) if hnum else float('-inf'))))
    print(name, " ".join(f"{t}:{d:.0f}/{m:.1f}/{h:.1f}" for t, d, m, h in out if t % 5 == 0 or t == N))


report("root(1,1)", R[(1, 1)])
report("u_r0*u_c0", mul(UU["r0"], UU["c0"]))
report("u_r0*v_c0", mul(UU["r0"], VV["c0"]))
report("v_r0*v_c0", mul(VV["r0"], VV["c0"]))
report("u_d1*u_d2", mul(UU["d1"], UU["d2"]))
report("u_r-1*v_c1", mul(UU["r-1"], VV["c1"]))
# a random degree-1 combination of all 121 coordinates with small integer coefficients
random.seed(1)
coords = [R[k] for k in R]
names = list(lines)
for a in range(8):
    for b in range(a + 1, 8):
        L, M = names[a], names[b]
        coords += [mul(UU[L], UU[M]), mul(UU[L], VV[M]), mul(VV[L], UU[M]), mul(VV[L], VV[M])]
lin = zero()
for c in coords:
    k = random.randint(-3, 3)
    lin = add(lin, c, 1, k)
report("rand_lin", lin)
report("rand_lin^2", mul(lin, lin))
