# Exact calibration of a multi-point, multi-prime system on X (normal model), D = 1 or 2.
# Points given as ETA9:SHEET8 strings (rational lifts, or a Q(i)/Q(sqrt-2) lift with its conjugate:
# then the conditions are taken over Q via real/imaginary parts in the quadratic field).
# Series in (U,V), u = 8U, v = 8V.  Progressive integer kernel + LLL, one jet degree at a time.
# Bound:  log2 e >= (t * GAINBITS - log2||F||_1)/D - log2(4*sqrt(2)).
# usage: sage calibq.sage D NT GAINBITS FIELD pt1 pt2 ...   (FIELD = 1, -1 or -2: the quadratic field)
import sys, time, itertools, random
from math import log2
D = int(sys.argv[1]); NT = int(sys.argv[2]); GAIN = float(sys.argv[3]); FD = int(sys.argv[4]); import os
PTS = os.environ['PTS'].split() if os.environ.get('PTS') else sys.argv[5:]
K = QQ if FD == 1 else QuadraticField(FD, 'w')
w = K.gen() if FD != 1 else K(1)
R = PolynomialRing(K, 'U,V'); U, V = R.gens()
def trunc(f): return R({e: c for e, c in f.dict().items() if e[0] + e[1] < NT})
def tmul(f, g): return trunc(f * g)
def binom_series(x, alpha):
    s = R(1); p = R(1); c = QQ(1)
    for n in range(1, NT):
        p = tmul(p, x); c = c * (alpha - n + 1) / n
        if p == 0: break
        s += c * p
    return s
def sqrtc(c):  # c in {4,-4,2,-2}
    if c == 4: return K(2)
    if c == -4: return 2 * K(-1).sqrt()
    if c == 2: return K(2).sqrt()
    if c == -2: return K(-2).sqrt()
RR_ = [(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1)]
lines = []
for j in (-1, 0, 1): lines.append(((0, j), (-1, j), (1, j)))
for i in (-1, 0, 1): lines.append(((i, 0), (i, -1), (i, 1)))
lines.append(((0, 0), (-1, -1), (1, 1))); lines.append(((0, 0), (-1, 1), (1, -1)))
base_roots = {(i, j): binom_series(8 * i * U + 8 * j * V, QQ(1) / 2) for (i, j) in RR_}
def coords_at(ptstr):
    es, ss = ptstr.split(':')
    eta = dict(zip(RR_, [1 if c == '+' else -1 for c in es])); sg = [1 if c == '+' else -1 for c in ss]
    roots = {c: eta[c] * base_roots[c] for c in RR_}
    co = [roots[c] for c in RR_]
    UU, VV = {}, {}
    for L in range(8):
        wq, x, y = lines[L]
        g = 2 * roots[wq] + roots[x] + roots[y]; h = 2 * roots[wq] - roots[x] - roots[y]; b = roots[x] - roots[y]
        g0 = 2 * eta[wq] + eta[x] + eta[y]; h0 = 2 * eta[wq] - eta[x] - eta[y]
        if g0 != 0:
            UU[L] = sg[L] * sqrtc(g0) * binom_series(g / g0 - 1, QQ(1) / 2)
            VV[L] = tmul(b, binom_series(UU[L] / (sg[L] * sqrtc(g0)) - 1, QQ(-1))) / (sg[L] * sqrtc(g0))
        else:
            VV[L] = sg[L] * sqrtc(h0) * binom_series(h / h0 - 1, QQ(1) / 2)
            UU[L] = tmul(b, binom_series(VV[L] / (sg[L] * sqrtc(h0)) - 1, QQ(-1))) / (sg[L] * sqrtc(h0))
    for L in range(8):
        for M in range(L + 1, 8):
            co += [tmul(UU[L], UU[M]), tmul(UU[L], VV[M]), tmul(VV[L], UU[M]), tmul(VV[L], VV[M])]
    return co
t0 = time.time()
CO = [coords_at(p) for p in PTS]
def coeffs_rational(c):  # list of rationals: c itself, or (a, b) for c = a + b*w
    if FD == 1: return [QQ(c)]
    v = K(c).list(); return [QQ(v[0]), QQ(v[1])]
nonint = sum(1 for co in CO for f in co for c in f.coefficients() for q in coeffs_rational(c) if q.denominator() != 1)
print("points", len(PTS), "coords built", int(time.time() - t0), "s; non-integral coefficient parts:", nonint); sys.stdout.flush()
# basis of V_D: for D=1 the 121 coordinates (same index set at every point)
if D == 1:
    basis_idx = [(k,) for k in range(121)]
else:
    random.seed(int(3)); pr = 1000003
    cols = [(a, n - a) for n in range(NT) for a in range(n + 1)]
    M = matrix(GF(pr), 0, len(cols)); basis_idx = []
    cands = list(itertools.combinations_with_replacement(range(121), 2)); random.shuffle(cands)
    for m in cands:
        f = tmul(CO[0][m[0]], CO[0][m[1]]); d = {tuple(e): c for e, c in f.dict().items()}
        v = vector(GF(pr), [d.get(c, 0) for c in cols]); M2 = M.stack(v)
        if M2.rank() > M.nrows():
            M = M2; basis_idx.append(m)
        if len(basis_idx) >= 1943: break
nb = len(basis_idx)
def ser(pi, m):
    f = CO[pi][m[0]]
    for k in m[1:]: f = tmul(f, CO[pi][k])
    return {tuple(e): c for e, c in f.dict().items()}
SER = [[ser(pi, m) for m in basis_idx] for pi in range(len(PTS))]
print("basis", nb, int(time.time() - t0), "s"); sys.stdout.flush()
Kz = identity_matrix(ZZ, nb); res = []
for deg in range(NT):
    cdeg = [(a, deg - a) for a in range(deg + 1)]
    colsv = []
    for pi in range(len(PTS)):
        for c in cdeg:
            parts = [coeffs_rational(SER[pi][i].get(c, 0)) for i in range(nb)]
            for q in range(len(parts[0])):
                colsv.append([parts[i][q] for i in range(nb)])
    A = matrix(QQ, colsv).transpose()
    A = (A * A.denominator()).change_ring(ZZ)
    Mk = Kz * A
    C = matrix(ZZ, pari(Mk.transpose()).matkerint()).transpose()
    if C.nrows() == 0:
        print(f"order {deg+1}: kernel 0"); break
    Kz = (C * Kz).LLL()
    t = deg + 1
    norms = sorted(sum(abs(x) for x in r) for r in Kz.rows())
    val = (t * GAIN - log2(norms[0])) / D - log2(4 * 2 ** 0.5)
    res.append((t, Kz.nrows(), log2(norms[0]), val * 0.30103))
    print(f"t={t} kernel={Kz.nrows()} log2||F||_1={log2(norms[0]):.1f} (2nd {log2(norms[min(1,len(norms)-1)]):.1f}) -> log10 e >= {val*0.30103:.2f} [{time.time()-t0:.0f}s]")
    sys.stdout.flush()
print("BEST", max(res, key=lambda x: x[3]) if res else None)
