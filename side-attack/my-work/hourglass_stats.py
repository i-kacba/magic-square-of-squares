# Empirical calibration of the random model for the hourglass relation x+y=z in D(e).
# D(e) = { d>0 : e^2-d and e^2+d are positive squares } = { 2uv : u^2+v^2=e^2, u>v>0 }.
import sys, math
import numpy as np
from math import gcd, isqrt
N = int(sys.argv[1]); K = 60
D = {}
m = 2
while m*m + 1 <= N:
    for n in range(1 + (m % 2), m, 2):
        if gcd(m, n) != 1: continue
        h = m*m + n*n
        if h > N: break
        u, v = m*m - n*n, 2*m*n
        k = 1
        while k*h <= N:
            D.setdefault(k*h, []).append(2*(k*u)*(k*v))
            k += 1
    m += 1
# dyadic ranges
edges = [2**j for j in range(6, 40) if 2**j <= 2*N]
hist = {E: np.zeros(2*K+1, dtype=np.int64) for E in edges}
pairs = {E: 0 for E in edges}; model = {E: 0.0 for E in edges}; ecount = {E: 0 for E in edges}
exact = []
for e, lst in D.items():
    if len(lst) < 3: continue
    a = np.array(sorted(lst), dtype=np.int64)
    assert (a % 24 == 0).all()
    E = next(x for x in edges if e <= x)
    i, j = np.triu_indices(len(a), 1)
    s = a[i] + a[j]
    s = s[s < e*e]
    pairs[E] += len(s); ecount[E] += 1
    model[E] += len(s) * 24.0 * len(a) / (e*e)   # uniform-density prediction per unit Delta-bin
    # all z within 24K of each s
    lo = np.searchsorted(a, s - 24*K, 'left'); hi = np.searchsorted(a, s + 24*K, 'right')
    for t in np.nonzero(hi > lo)[0]:
        for z in a[lo[t]:hi[t]]:
            dl = int((s[t] - z)//24)
            hist[E][dl + K] += 1
            if dl == 0: exact.append((e, int(s[t])))
print("N =", N, " exact hourglass hits:", exact)
print("range_hi  #e(|D|>=3)  pairs   exact  mean_bin(1<=|D|<=%d)  uniform_model" % K)
tot_bin = 0.0; tot_model = 0.0
for E in edges:
    h = hist[E]; nb = (h.sum() - h[K]) / (2*K)
    tot_bin += nb; tot_model += model[E]
    if pairs[E]: print(f"{E:>9} {ecount[E]:>9} {pairs[E]:>10} {h[K]:>5} {nb:>12.4f} {model[E]:>12.4f}")
print(f"total expected exact hits for e<=N: empirical-bin {tot_bin:.3f}, uniform model {tot_model:.3f}")
allh = sum(hist.values())
print("residue structure of Delta mod 5,7 (counts):")
for q in (5, 7, 11, 13):
    c = np.zeros(q, dtype=np.int64)
    for dl in range(-K, K+1):
        c[dl % q] += allh[dl + K]
    print(q, c.tolist())
