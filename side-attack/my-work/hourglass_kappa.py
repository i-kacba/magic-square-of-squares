# Correlation factor kappa between the uniform random model and observed near-hourglasses,
# then Rankin-type upper bounds for the expected number of solutions beyond a search limit.
import sys, math
import numpy as np
from math import gcd
N = int(sys.argv[1]); eta = 0.002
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
            D.setdefault(k*h, []).append(2*(k*u)*(k*v)); k += 1
    m += 1
edges = [2**j for j in range(8, 40) if 2**j <= 2*N]
obs = {E: 0 for E in edges}; mod = {E: 0.0 for E in edges}; ex = {E: 0.0 for E in edges}
obs4 = {E: 0 for E in edges}; mod4 = {E: 0.0 for E in edges}; ex4 = {E: 0.0 for E in edges}
for e, lst in D.items():
    if len(lst) < 3: continue
    a = np.array(sorted(lst), dtype=np.int64); e2 = e*e; w = eta*e2
    E = next(x for x in edges if e <= x)
    i, j = np.triu_indices(len(a), 1)
    x = a[i]; y = a[j]; s = x + y; keep = s < e2; x = x[keep]; y = y[keep]; s = s[keep]
    c3 = np.searchsorted(a, s + w, 'right') - np.searchsorted(a, s - w, 'left')
    dlt = y - x
    c4 = np.searchsorted(a, dlt + w, 'right') - np.searchsorted(a, dlt - w, 'left')
    obs[E] += int(c3.sum()); mod[E] += len(s) * 2*eta*len(a)
    ex[E] += len(s) * 24.0*len(a)/e2
    obs4[E] += int((c3*c4).sum()); mod4[E] += len(s) * (2*eta*len(a))**2
    ex4[E] += len(s) * (24.0*len(a)/e2)**2
print(f"N={N} eta={eta}")
print("range_hi   near3_obs  near3_model  kappa3 | near4_obs  near4_model kappa4 | E[exact hourglass]  E[exact full]")
for E in edges:
    if mod[E] == 0: continue
    print(f"{E:>9} {obs[E]:>10} {mod[E]:>11.1f} {obs[E]/mod[E]:>7.3f} | {obs4[E]:>9} {mod4[E]:>11.1f} {obs4[E]/max(mod4[E],1e-9):>6.3f} | {ex[E]:>12.5f} {ex4[E]:>12.3e}")
print(f"sum over e<=N: E[hourglass]={sum(ex.values()):.4f}  E[full square]={sum(ex4.values()):.3e}")

# Rankin bounds for the tail e > X over e composed of primes = 1 mod 4 (primitive centers)
def primes_1mod4(limit):
    sieve = bytearray([1])*(limit+1); sieve[0:2] = b'\x00\x00'
    for p in range(2, int(limit**0.5)+1):
        if sieve[p]: sieve[p*p::p] = bytearray(len(sieve[p*p::p]))
    return [p for p in range(5, limit+1, 4) if sieve[p]]
P = primes_1mod4(5_000_000)
def log_euler(power, sigma):
    # log prod_p sum_k (2k+1)^power p^(-k sigma), plus crude tail bound for p > limit
    t = 0.0
    for p in P:
        q = p**(-sigma); ssum = 1.0; term = 1.0; k = 1
        while True:
            term = (2*k+1)**power * q**k
            ssum += term
            if term < 1e-18: break
            k += 1
        t += math.log(ssum)
    L = P[-1]
    t += (3**power) * 0.5 * L**(1-sigma) / ((sigma-1) * math.log(L)) * 1.05
    return t
for X in (1e15, 5e12):
    for power, expo, const, name in ((4, 4, 288/16, "full square"), (3, 2, 12/8, "hourglass")):
        best = None
        for sig100 in range(105, expo*100, 5):
            sigma = sig100/100
            val = math.log(const) - (expo - sigma)*math.log(X) + log_euler(power, sigma)
            if best is None or val < best[0]: best = (val, sigma)
        print(f"X={X:.0e}: expected # {name} with center root > X  <=  10^{best[0]/math.log(10):.1f}  (sigma={best[1]})")
