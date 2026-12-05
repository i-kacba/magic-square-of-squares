# Exact calibration in one Klein block: integer forms of degree D in Klein-eigen
# coordinates (4 x parity parts of the coordinates = +-sums of <= 4 coordinates),
# vanishing to order t at p; LLL on the integer kernel lattice.
# Series in (U,V), u = 8U, v = 8V (integral).  Bound with coordinates <= 4*c*e:
#   log2 e >= (t log2 7 - log2||F||_1)/D - log2(4*4*sqrt(2)).
# usage: sage calib2.sage SMASK D BLOCK(00|11|10|01) NTRUNC DIMBLOCK t1,t2,...
import sys, time
from math import log2
SMASK = int(sys.argv[1]); D = int(sys.argv[2]); BLK = sys.argv[3]; NT = int(sys.argv[4])
DIMB = int(sys.argv[5]); TL = [int(x) for x in sys.argv[6].split(',')]
rho, sig = int(BLK[0]), int(BLK[1])
R = PolynomialRing(QQ, 'U,V'); U, V = R.gens()
mons_deg = {}
def trunc(f, n=NT):
    return R({e: c for e, c in f.dict().items() if e[0] + e[1] < n})
def tmul(f, g):
    return trunc(f * g)
def binom_series(x, alpha):  # (1+x)^alpha, x without constant term
    s = R(1); p = R(1); c = QQ(1)
    for n in range(1, NT):
        p = tmul(p, x); c = c * (alpha - n + 1) / n
        if p == 0: break
        s += c * p
    return s
t0 = time.time()
roots = {}
for i in (-1, 0, 1):
    for j in (-1, 0, 1):
        roots[(i, j)] = binom_series(8 * i * U + 8 * j * V, QQ(1) / 2)
lines = []
for j in (-1, 0, 1): lines.append(((0, j), (-1, j), (1, j)))
for i in (-1, 0, 1): lines.append(((i, 0), (i, -1), (i, 1)))
lines.append(((0, 0), (-1, -1), (1, 1))); lines.append(((0, 0), (-1, 1), (1, -1)))
coords = [roots[(i, j)] for i in (-1, 0, 1) for j in (-1, 0, 1)]
UU, VV = {}, {}
for L in range(8):
    if not (SMASK >> L) & 1: continue
    w, x, y = lines[L]
    g4 = (2 * roots[w] + roots[x] + roots[y]) / 4
    UU[L] = 2 * binom_series(g4 - 1, QQ(1) / 2)
    inv = binom_series(UU[L] / 2 - 1, QQ(-1)) / 2
    VV[L] = tmul(roots[x] - roots[y], inv)
for L in range(8):
    for M in range(L + 1, 8):
        if (SMASK >> L) & 1 and (SMASK >> M) & 1:
            coords += [tmul(UU[L], UU[M]), tmul(UU[L], VV[M]), tmul(VV[L], UU[M]), tmul(VV[L], VV[M])]
print("coords", len(coords), "built in", int(time.time() - t0), "s; nonintegral:",
      sum(1 for c in coords for v in c.coefficients() if v.denominator() != 1))
def part(f, a, b):  # 4 x parity part (rho,sigma) = (a,b)
    return R({e: 4 * c for e, c in f.dict().items() if e[0] % 2 == a and e[1] % 2 == b})
eig = {}
for a in (0, 1):
    for b in (0, 1):
        eig[(a, b)] = [p for p in (part(c, a, b) for c in coords) if p != 0]
# greedy basis of each eigen-space of V_1 (mod prime)
pr = 1000003
cols_all = [(a, n - a) for n in range(NT) for a in range(n + 1)]
def vecmod(f, cols):
    d = {tuple(e): c for e, c in f.dict().items()}; return vector(GF(pr), [d.get(c, 0) for c in cols])
def greedy(cands, target, cols):
    M = matrix(GF(pr), 0, len(cols)); out = []
    for f in cands:
        v = vecmod(f, cols); M2 = M.stack(v)
        if M2.rank() > M.nrows():
            M = M2; out.append(f)
            if len(out) >= target: break
    return out
eb = {}
for k in eig:
    cols = [c for c in cols_all if c[0] % 2 == k[0] and c[1] % 2 == k[1]]
    eb[k] = greedy(eig[k], 10**9, cols)
print("V_1 eigen dims", {k: len(v) for k, v in eb.items()}, int(time.time() - t0), "s")
# candidates for block chi of V_D: products of D eigen-coordinates with product character chi
import itertools, random
random.seed(int(7))
keys = list(eb)
cols = [c for c in cols_all if c[0] % 2 == rho and c[1] % 2 == sig]
cands = []
def gen():
    while True:
        ks = [random.choice(keys) for _ in range(D - 1)]
        a = sum(k[0] for k in ks) % 2; b = sum(k[1] for k in ks) % 2
        last = ((rho - a) % 2, (sig - b) % 2)
        fs = [random.choice(eb[k]) for k in ks] + [random.choice(eb[last])]
        yield fs
M = matrix(GF(pr), 0, len(cols)); basis = []; tries = 0
for fs in gen():
    tries += 1
    f = fs[0]
    for g in fs[1:]:
        f = tmul(f, g)
    v = vecmod(f, cols); M2 = M.stack(v)
    if M2.rank() > M.nrows():
        M = M2; basis.append(f)
        if len(basis) >= DIMB: break
    if tries > 20 * DIMB: break
print("block", BLK, "basis", len(basis), "of", DIMB, "tries", tries, int(time.time() - t0), "s")
nb = len(basis)
dicts = [{tuple(e): c for e, c in f.dict().items()} for f in basis]
res = []
# progressive integer kernel: impose one jet degree at a time on an LLL-reduced basis
K = identity_matrix(ZZ, nb)
tstart = time.time()
for deg in range(NT):
    cdeg = [c for c in cols if c[0] + c[1] == deg]
    if cdeg:
        Ad = matrix(ZZ, nb, len(cdeg), lambda i, j: ZZ(dicts[i].get(cdeg[j], 0)))
        Mk = K * Ad
        C = matrix(ZZ, pari(Mk.transpose()).matkerint()).transpose()
        if C.nrows() == 0:
            print(f"order {deg+1}: kernel 0"); break
        K = (C * K).LLL()
    t = deg + 1
    norms = sorted(sum(abs(x) for x in r) for r in K.rows())
    n1 = norms[0]; n2 = norms[1] if len(norms) > 1 else norms[0]
    val = (t * log2(7) - log2(n1)) / D - log2(16 * 2 ** 0.5)
    res.append((t, K.nrows(), log2(n1), val * 0.30103))
    print(f"t={t} kernel={K.nrows()} log2||F||_1={log2(n1):.1f} (2nd {log2(n2):.1f}) -> log10 e >= {val * 0.30103:.2f}  [{time.time()-tstart:.0f}s]")
    sys.stdout.flush()
print("BEST", max(res, key=lambda x: x[3]) if res else None)
