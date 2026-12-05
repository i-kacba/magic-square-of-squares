# Mechanism C test: auxiliary functions at the trivial square.
# Every primitive solution has (A,B)=(a/m,b/m) in 8Z_2 x 8Z_2 and 3Z_3 x 3Z_3, where the nine roots
# Phi_c = sqrt(1+iA+jB) are convergent power series.  A form of degree w in the roots (a section of O_X(w))
# vanishing to order N at (0,0) gives an integer I with |I| <= (C e)^w (rho/6)^N (signs compatible at 2,3),
# so it excludes e < (6/rho)^(N/w)/C.   Here: the exact maximal N for w = 1,2,3,4 (mod a large prime).
import itertools, sys
p = (1 << 61) - 1
T = 42                                           # truncation degree
idx = {(k, l): n for n, (k, l) in enumerate((k, d - k) for d in range(T) for k in range(d + 1))}
def mul(f, g):
    h = {}
    for (k1, l1), c1 in f.items():
        for (k2, l2), c2 in g.items():
            if k1 + l1 + k2 + l2 < T:
                key = (k1 + k2, l1 + l2); h[key] = (h.get(key, 0) + c1 * c2) % p
    return h
# binomial(1/2, n) mod p
binom = [1]
for n in range(1, T): binom.append(binom[-1] * ((pow(2, p - 2, p) - (n - 1)) % p) % p * pow(n, p - 2, p) % p)
def phi(i, j):
    f = {}
    for n in range(T):
        for k in range(n + 1):                  # (iA+jB)^n = sum C(n,k) i^k j^(n-k) A^k B^(n-k)
            from math import comb
            c = binom[n] * comb(n, k) * (i ** k) * (j ** (n - k)) % p if (i or k == 0) and (j or n == k) else 0
            if i == 0 and k > 0: c = 0
            if j == 0 and n - k > 0: c = 0
            if c: f[(k, n - k)] = (f.get((k, n - k), 0) + c) % p
    return f
cells = [(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1)]
Phi = {c: phi(*c) for c in cells}
def rank_mod(rows):
    rows = [r[:] for r in rows]; rk = 0; ncol = len(rows[0]) if rows else 0
    for col in range(ncol):
        piv = next((r for r in range(rk, len(rows)) if rows[r][col]), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], p - 2, p)
        rows[rk] = [x * inv % p for x in rows[rk]]
        for r in range(len(rows)):
            if r != rk and rows[r][col]:
                f = rows[r][col]; rows[r] = [(x - f * y) % p for x, y in zip(rows[r], rows[rk])]
        rk += 1
        if rk == len(rows): break
    return rk
WMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 3
for w in range(1, WMAX + 1):
    # basis of degree-w part of the coordinate ring: squarefree monomials of size s<=w, s=w mod 2, times monomials in (1,A,B) of degree (w-s)/2
    funcs = []
    for s in range(w % 2, w + 1, 2):
        d = (w - s) // 2
        polys = [{(k, l): 1} for k in range(d + 1) for l in range(d + 1 - k)]
        polys = [{(k, l): 1} for dd in range(d + 1) for k in range(dd + 1) for l in [dd - k]] if d else [{(0, 0): 1}]
        # homogeneous in (m,a,b) of degree d  <->  all monomials A^k B^l with k+l<=d
        for S in itertools.combinations(cells, s):
            f = {(0, 0): 1}
            for c in S: f = mul(f, Phi[c])
            for q in polys: funcs.append(mul(f, q))
    dim = len(funcs)
    best = 0
    for N in range(1, T):
        ncond = N * (N + 1) // 2
        cols = [key for key in idx if key[0] + key[1] < N]
        rows = [[f.get(key, 0) for key in cols] for f in funcs]
        rk = rank_mod(rows)
        if dim - rk > 0: best = N
        else: break
    print(f"w={w}: dim H^0(O_X(w)) = {dim}; maximal vanishing order at the trivial point N = {best}; N/w = {best/w:.2f}; "
          f"naive count would give N with N(N+1)/2 < {dim}; excluded range e < (6/rho)^{best/w:.2f}/C")
