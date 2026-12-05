#!/usr/bin/env python3
"""Same test as hilbert_laws2.py with a restricted generator set, to localise a law.
Usage: hl3.py TYPEBITS GENSPEC [per_prime] [seed]
GENSPEC: comma list from {const, roots, sums, diffs, rho} or pair restrictions like
         "pairs=line" (sums/diffs only for two cells on a common progression).
"""
import sys, random, math, itertools
import hilbert_laws2 as H
from hilbert_laws import Span, row_from_bilinear, row_dyadic, row_real, val_unit

def main():
    tstr, spec = sys.argv[1], sys.argv[2].split(",")
    per_prime = int(sys.argv[3]) if len(sys.argv) > 3 else 300
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 5
    tbits = tuple(int(c) for c in tstr)
    # index layout of H.gen_values: 3 consts, 9 roots, (sum,diff) per pair, 8 rho
    keep = []
    names = []
    if "const" in spec:
        keep += [0, 1, 2]; names += ["-1", "2", "3"]
    if "roots" in spec:
        keep += list(range(3, 12)); names += [f"x{c}" for c in H.CELLS]
    online = {frozenset((L[a], L[b])) for L in H.PROG for a in range(3) for b in range(a + 1, 3)}
    for k, (c, d) in enumerate(H.PAIRS):
        if "pairs=line" in spec and frozenset((c, d)) not in online:
            continue
        if "sums" in spec:
            keep.append(12 + 2 * k); names.append(f"x{c}+x{d}")
        if "diffs" in spec:
            keep.append(13 + 2 * k); names.append(f"x{c}-x{d}")
    if "rho" in spec:
        keep += list(range(12 + 2 * len(H.PAIRS), H.NGEN)); names += [f"rho{k}" for k in range(8)]
    n = len(keep)
    upper = [((1 << n) - 1) ^ ((1 << (f + 1)) - 1) for f in range(n)]
    def odd_row(vals, p, prec):
        A = X = 0
        for k, gi in enumerate(keep):
            vu = val_unit(vals[gi], p, prec)
            if vu is None: return None
            v, u = vu
            if v & 1: A |= 1 << k
            if pow(u % p, (p - 1) // 2, p) != 1: X |= 1 << k
        return row_from_bilinear(n, A, X, p % 4 == 3, upper)
    def dy_row(vals, prec):
        A = E = O = 0
        for k, gi in enumerate(keep):
            y = vals[gi] % (1 << prec)
            if y == 0: return None
            v = (y & -y).bit_length() - 1
            if v > prec - 8: return None
            u = (y >> v) % 8
            if v & 1: A |= 1 << k
            if u in (3, 7): E |= 1 << k
            if u in (3, 5): O |= 1 << k
        return row_dyadic(n, A, E, O, upper)
    rng = random.Random(seed)
    W = Span()
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113]
    for p in primes:
        for roots, rho, prec in H.odd_boards(p, per_prime, rng, tbits):
            row = odd_row(H.gen_values(roots, rho), p, prec)
            if row: W.add(row)
    A2, A3, Ainf = {}, {}, {}
    for roots, rho, tb, info, prec in H.dyadic_boards(per_prime, rng):
        if tb != tbits: continue
        for _ in range(4):
            rho2 = [(x if rng.random() < 0.5 else -x) for x in rho]
            row = dy_row(H.gen_values(roots, rho2), prec)
            if row is not None: A2.setdefault(W.nf(row), info)
    for roots, rho, info, prec in H.triadic_boards(max(60, per_prime // 2), rng, tbits):
        for _ in range(4):
            rho2 = [(x if rng.random() < 0.5 else -x) for x in rho]
            row = odd_row(H.gen_values(roots, rho2), 3, prec)
            if row is not None: A3.setdefault(W.nf(row), info)
    got = 0
    while got < 2000:
        u = rng.uniform(-1, 1); v = rng.uniform(-1, 1)
        if abs(u) + abs(v) >= 1 or min(abs(u), abs(v), abs(abs(u) - abs(v))) < 1e-3: continue
        got += 1
        roots = {(i, j): math.sqrt(1 + i * u + j * v) for (i, j) in H.CELLS}
        vals = H.gen_values(roots, [1.0] * 8)
        NEG = 0
        for k, gi in enumerate(keep):
            if vals[gi] < 0: NEG |= 1 << k
        Ainf.setdefault(W.nf(row_real(n, NEG, upper)), (round(u, 3), round(v, 3)))
    hits = sum(1 for t3 in A3 for ti in Ainf if (t3 ^ ti) in A2)
    print(f"RESULT type {tstr} spec={','.join(spec)} gens={n} rank={W.rank()}/{n*(n-1)//2} |A2|={len(A2)} |A3|={len(A3)} |Ainf|={len(Ainf)} zero-sum={hits}/{len(A3)*len(Ainf)} {'COMPATIBLE' if hits else 'OBSTRUCTED'}", flush=True)

main()
