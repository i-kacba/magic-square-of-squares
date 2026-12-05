# Calibration of the Siegel estimate: exact integer kernels + LLL on small cases.
# Coordinates as exact power series in (U,V) with u = 8U, v = 8V (u=a/m, v=b/m);
# integrality in (U,V) is checked.  For each t: lattice of integer forms (in a fixed
# monomial basis of V_D) whose Taylor coefficients of order < t vanish; LLL; report
# log2 of the smallest ||F||_1 and the resulting (one-prime, l=7) bound
#   log2 e >= (t*log2(7) - log2||F||_1)/D - log2(4*sqrt(2)).
# usage: sage calib.sage MODEL SMASK D TMAX
import sys, itertools
from math import log2
MODEL = sys.argv[1]; SMASK = int(sys.argv[2]); D = int(sys.argv[3]); TMAX = int(sys.argv[4])
TLIST = [int(x) for x in sys.argv[5].split(',')] if len(sys.argv) > 5 else None
N = TMAX  # truncation: keep total degree < N

def zero():
    return {}

def mul(A, B):
    C = {}
    for (a1, b1), x in A.items():
        for (a2, b2), y in B.items():
            if a1 + a2 + b1 + b2 < N:
                k = (a1 + a2, b1 + b2); C[k] = C.get(k, 0) + x * y
    return {k: v for k, v in C.items() if v}

def add(A, B, ca=1, cb=1):
    C = dict((k, ca * v) for k, v in A.items())
    for k, v in B.items():
        C[k] = C.get(k, 0) + cb * v
    return {k: v for k, v in C.items() if v}

def sqrt1(F):  # F[(0,0)] = 1, rational coefficients
    S = {(0, 0): QQ(1)}
    for t in range(1, N):
        acc = {}
        items = [(k, v) for k, v in S.items()]
        for (a1, b1), x in items:
            k1 = a1 + b1
            if k1 == 0 or k1 >= t: continue
            for (a2, b2), y in items:
                if a2 + b2 == t - k1:
                    kk = (a1 + a2, b1 + b2); acc[kk] = acc.get(kk, 0) + x * y
        for a in range(t + 1):
            b = t - a
            val = (F.get((a, b), 0) - acc.get((a, b), 0)) / 2
            if val: S[(a, b)] = val
    return S

def inv(Ufs):
    u0 = Ufs[(0, 0)]; Q = {(0, 0): 1 / u0}
    for t in range(1, N):
        for a in range(t + 1):
            b = t - a; s = 0
            for (a1, b1), x in Ufs.items():
                if (a1, b1) == (0, 0) or a1 > a or b1 > b: continue
                s += x * Q.get((a - a1, b - b1), 0)
            if s: Q[(a, b)] = -s / u0
    return Q

# series in u,v then rescale to U,V (u = 8U)
def root(i, j):
    return sqrt1({(0, 0): QQ(1), (1, 0): QQ(i), (0, 1): QQ(j)} if True else None)

R = {}
for i in (-1, 0, 1):
    for j in (-1, 0, 1):
        F = {(0, 0): QQ(1)}
        if i: F[(1, 0)] = QQ(i)
        if j: F[(0, 1)] = QQ(j)
        R[(i, j)] = sqrt1(F)
lines = []
for j in (-1, 0, 1): lines.append(((0, j), (-1, j), (1, j)))
for i in (-1, 0, 1): lines.append(((i, 0), (i, -1), (i, 1)))
lines.append(((0, 0), (-1, -1), (1, 1))); lines.append(((0, 0), (-1, 1), (1, -1)))
coords = [R[(i, j)] for i in (-1, 0, 1) for j in (-1, 0, 1)]
names = [f"z{i}{j}" for i in (-1, 0, 1) for j in (-1, 0, 1)]
if SMASK:
    UU, VV = {}, {}
    for L in range(8):
        if not (SMASK >> L) & 1: continue
        w, x, y = lines[L]
        g = add(add(R[w], R[w]), add(R[x], R[y]))
        s = sqrt1({k: v / 4 for k, v in g.items()})
        UU[L] = {k: 2 * v for k, v in s.items()}
        VV[L] = mul(add(R[x], R[y], 1, -1), inv(UU[L]))
    for L in range(8):
        for M in range(L + 1, 8):
            if (SMASK >> L) & 1 and (SMASK >> M) & 1:
                coords += [mul(UU[L], UU[M]), mul(UU[L], VV[M]), mul(VV[L], UU[M]), mul(VV[L], VV[M])]
                names += [f"uu{L}{M}", f"uv{L}{M}", f"vu{L}{M}", f"vv{L}{M}"]

def rescale(S):  # to (U,V): coefficient * 8^(a+b)
    return {k: v * 8 ** (k[0] + k[1]) for k, v in S.items()}
coords = [rescale(c) for c in coords]
nonint = sum(1 for c in coords for v in c.values() if v.denominator() != 1)
print("coordinates", len(coords), "non-integral coefficients in (U,V):", nonint)
coords = [{k: ZZ(v) if v.denominator() == 1 else v for k, v in c.items()} for c in coords]

# monomial basis of V_D: greedy over monomials of degree D, independent jets mod a prime
mons = list(itertools.combinations_with_replacement(range(len(coords)), D))
cols = [(a, t - a) for t in range(N) for a in range(t + 1)]
cidx = {c: n for n, c in enumerate(cols)}
pr = 1000003
basis, series, rows_modp = [], [], []
Mp = matrix(GF(pr), 0, len(cols))
rank = 0
import random
random.seed(int(1))
random.shuffle(mons)
cache = {}
for m in mons:
    S = coords[m[0]]
    for idx in m[1:]:
        S = mul(S, coords[idx])
    v = vector(GF(pr), len(cols))
    for k, x in S.items():
        v[cidx[k]] = x
    M2 = Mp.stack(v)
    if M2.rank() > rank:
        Mp = M2; rank += 1; basis.append(m); series.append(S)
    if len(mons) > 4000 and rank >= 0 and len(basis) and False:
        pass
print("D", D, "dim V_D (jets < N)", rank)
nb = len(basis)
best = []
for t in (TLIST or range(1, N + 1)):
    ct = [c for c in cols if c[0] + c[1] < t]
    A = matrix(QQ, nb, len(ct), lambda i, j: series[i].get(ct[j], 0))
    Ai = (A * A.denominator()).change_ring(ZZ)
    Kz = matrix(ZZ, pari(Ai.transpose()).matkerint()).transpose()
    if Kz.nrows() == 0:
        break
    import time; t0 = time.time()
    L = Kz.LLL()
    n1 = min(sum(abs(x) for x in r) for r in L.rows() if r != 0)
    val = (t * log2(7) - log2(n1)) / D - log2(4 * 2 ** 0.5)
    best.append((t, Kz.nrows(), log2(n1), val))
    print(f"[{time.time()-t0:.0f}s] t={t} kernel={Kz.nrows()} log2||F||_1={log2(n1):.1f} -> log10 e >= {val * 0.30103:.2f}")
print("BEST", max(best, key=lambda x: x[3]))
