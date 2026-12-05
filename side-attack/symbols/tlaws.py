#!/usr/bin/env python3
"""Tangent-form laws from the 4-cell quadrics (generalised 'sphere character' laws).

For four cells c_k = (i_k, j_k), no three collinear, there is a unique relation
sum lambda_k x_k^2 = 0 among the squares of their roots.  For signs eps the tangent form
t = sum lambda_k eps_k x_k cuts the quadric in two lines conjugate over Q(sqrt d),
d = squarefree part of prod lambda_k, so the quaternion algebra (d, t) is unramified on the
surface: (d, t)_p = 1 for p >= 5 on primitive boards, hence
        (d, t)_2 (d, t)_3 (d, t)_inf = 1    for a global board with positive roots.
This script (1) checks local triviality at p >= 5 on random local boards,
(2) samples the vectors at 2, 3, infinity and looks for zero-sum triples.
"""
import sys, random, math, itertools
from hilbert_laws import CELLS_ALL as CELLS, dyadic_sqrt, padic_sqrt, local_boards_odd, val_unit

def det3(p, q, r):
    return (q[0]*r[1]-q[1]*r[0]) - (p[0]*r[1]-p[1]*r[0]) + (p[0]*q[1]-p[1]*q[0])

def sqf(n):
    s = 1 if n > 0 else -1
    n = abs(n); d = 2
    while d * d <= n:
        c = 0
        while n % d == 0:
            n //= d; c += 1
        if c & 1: s *= d
        d += 1
    return s * n

QUADS = []
for S in itertools.combinations(range(9), 4):
    pts = [CELLS[k] for k in S]
    if any(det3(*tr) == 0 for tr in itertools.combinations(pts, 3)):
        continue
    lam = [det3(pts[1], pts[2], pts[3]), -det3(pts[0], pts[2], pts[3]),
           det3(pts[0], pts[1], pts[3]), -det3(pts[0], pts[1], pts[2])]
    g = math.gcd(math.gcd(lam[0], lam[1]), math.gcd(lam[2], lam[3]))
    lam = [l // g for l in lam]
    assert sum(lam) == 0 and sum(l * p[0] for l, p in zip(lam, pts)) == 0 and sum(l * p[1] for l, p in zip(lam, pts)) == 0
    d = sqf(lam[0] * lam[1] * lam[2] * lam[3])
    if d != 1:
        QUADS.append((S, lam, d))
EPS = [(1, e2, e3, e4) for e2 in (1, -1) for e3 in (1, -1) for e4 in (1, -1)]
NCOORD = len(QUADS) * len(EPS)

def hilbert_odd(p, d, v, u):
    """(d, p^v u)_p for odd p, d a p-adic integer with valuation dv <= 1."""
    dv = 0
    while d % p == 0:
        d //= p; dv += 1
    s = 1
    if dv & 1 and v & 1 and p % 4 == 3: s = -s
    if v & 1 and pow(d % p, (p - 1) // 2, p) != 1: s = -s
    if dv & 1 and pow(u % p, (p - 1) // 2, p) != 1: s = -s
    return s

def hilbert_two(d, v, u8):
    dv = 0
    while d % 2 == 0:
        d //= 2; dv += 1
    d8 = d % 8
    eps = lambda x: 1 if x in (3, 7) else 0
    om = lambda x: 1 if x in (3, 5) else 0
    e = eps(d8) * eps(u8) + dv * om(u8) + v * om(d8)
    return -1 if e & 1 else 1

def vector(roots, place, prec=None):
    """bit vector over (quad, eps); roots = list of 9 signed roots. None if precision fails."""
    out = 0
    k = 0
    for S, lam, d in QUADS:
        xs = [roots[i] for i in S]
        for eps in EPS:
            t = sum(l * e * x for l, e, x in zip(lam, eps, xs))
            if place == 0:
                s = -1 if (d < 0 and t < 0) else 1
            elif place == 2:
                y = t % (1 << prec)
                if y == 0: return None
                v = (y & -y).bit_length() - 1
                if v > prec - 10: return None
                s = hilbert_two(d, v, (y >> v) % 8)
            else:
                vu = val_unit(t, place, prec)
                if vu is None: return None
                s = hilbert_odd(place, d, vu[0], vu[1])
            if s < 0: out |= 1 << k
            k += 1
    return out

def main():
    rng = random.Random(4)
    print(f"{len(QUADS)} four-cell quadrics with nonsquare discriminant; classes d: "
          f"{sorted(set(q[2] for q in QUADS))}; coordinates {NCOORD}")
    # (1) triviality at p >= 5
    for p in (5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 73):
        bad = tot = nz = 0
        for roots, prec, _ in local_boards_odd(p, CELLS, 250, rng, K=14):
            for _ in range(8):
                sr = [(roots[c] if rng.random() < 0.5 else -roots[c]) for c in CELLS]
                vec = vector(sr, p, prec - 2)
                if vec is None: continue
                tot += 1
                if vec: bad += 1
        print(f"  p={p}: local boards with signs {tot}, with a nontrivial (d,t)_p: {bad}", flush=True)
    # (2) places 2, 3, infinity
    A2, A3, Ainf = {}, {}, {}
    K = 160; P = 1 << K
    for _ in range(int(sys.argv[1]) if len(sys.argv) > 1 else 400):
        al, be = rng.randrange(3, 10), rng.randrange(3, 10)
        a = ((rng.randrange(P) | 1) << al) % P; b = ((rng.randrange(P) | 1) << be) % P
        m = (1 + 8 * rng.randrange(P)) % P
        base = [dyadic_sqrt((m + i * a + j * b) % P, K - 2) for (i, j) in CELLS]
        for pat in rng.sample(range(512), 64):
            sr = [(-base[k] if (pat >> k) & 1 else base[k]) for k in range(9)]
            vec = vector(sr, 2, K - 6)
            if vec is not None:
                A2.setdefault(vec, []).append((al, be))
    P3 = 3 ** 40
    for _ in range(300):
        al, be = rng.choice([1, 1, 2, 3, 4]), rng.choice([1, 1, 2, 3, 4])
        a = 3 ** al * rng.randrange(1, P3) % P3; b = 3 ** be * rng.randrange(1, P3) % P3
        m = (1 + 3 * rng.randrange(P3)) % P3
        base = [padic_sqrt((m + i * a + j * b) % P3, 3, 40) for (i, j) in CELLS]
        for pat in rng.sample(range(512), 64):
            sr = [(-base[k] if (pat >> k) & 1 else base[k]) for k in range(9)]
            vec = vector(sr, 3, 34)
            if vec is not None:
                A3.setdefault(vec, []).append((al, be))
    got = 0
    while got < 4000:
        u = rng.uniform(-1, 1); v = rng.uniform(-1, 1)
        if abs(u) + abs(v) >= 1: continue
        got += 1
        roots = [math.sqrt(1 + i * u + j * v) for (i, j) in CELLS]
        Ainf.setdefault(vector(roots, 0), (round(u, 3), round(v, 3)))
    print(f"|A2|={len(A2)} |A3|={len(A3)} |Ainf|={len(Ainf)}")
    hits = 0; vals2 = {}; vals3 = {}
    for t3 in A3:
        for ti in Ainf:
            if (t3 ^ ti) in A2:
                hits += 1
                for ab in A2[t3 ^ ti]: vals2[ab] = vals2.get(ab, 0) + 1
                for ab in A3[t3]: vals3[ab] = vals3.get(ab, 0) + 1
    print(f"zero-sum (3,inf) pairs: {hits} of {len(A3) * len(Ainf)}")
    all2 = {}
    for lst in A2.values():
        for ab in lst: all2[ab] = all2.get(ab, 0) + 1
    print("2-adic valuation pairs (v2(a), v2(b)) sampled:", sorted(all2))
    print("2-adic valuation pairs compatible:", sorted(vals2))
    print("3-adic valuation pairs compatible:", sorted(vals3))

main()
