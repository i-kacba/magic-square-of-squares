#!/usr/bin/env python3
"""Residue behaviour on codimension-one strata of type-0 local boards, for large primes.

Stratum 'zero cell z': m + z.(a,b) = 0 mod p.  Normalise so that a chosen nonzero cell is 1.
For every board on the stratum (all other cells nonzero squares, signs such that every
g_L = 2w+x+y is a nonzero square mod p) record the quadratic character of every root and of -1,2,3.
Reports, for each root X, the counts of chi(X) = +1 / -1.
"""
import sys, itertools
PROG = ([((i, -1), (i, 0), (i, 1)) for i in (-1, 0, 1)] +
        [((-1, j), (0, j), (1, j)) for j in (-1, 0, 1)] +
        [((-1, -1), (0, 0), (1, 1)), ((-1, 1), (0, 0), (1, -1))])
CELLS = [(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1)]
NAME = {(-1,-1):"B",(-1,0):"c1",(-1,1):"D",(0,-1):"c2",(0,0):"e",(0,1):"c3",(1,-1):"F",(1,0):"c4",(1,1):"H"}

def primes_in(lo, hi, cond):
    out = []
    n = lo
    while n < hi:
        if cond(n) and all(n % d for d in range(2, int(n ** 0.5) + 1)):
            out.append(n)
        n += 1
    return out

def stratum(p, z, tbits=(0,)*8, maxboards=10**9):
    """yield dict root residues (with all valid sign patterns up to global sign of nothing)."""
    sqrt = [0] * p
    isq = bytearray(p)
    for x in range(1, (p + 1) // 2):
        s = x * x % p
        sqrt[s] = x
        isq[s] = 1
    inv2 = (p + 1) // 2
    zi, zj = z
    # parametrise the line m = -(zi a + zj b): points (a:b) of P^1, scale so that centre value... 
    # use affine charts b = 1 (a free) and (a,b) = (1,0); then scale by a nonsquare as second class.
    nonsq = next(x for x in range(2, p) if not isq[x])
    others = [c for c in CELLS if c != z]
    count = 0
    for a, b in itertools.chain(((a, 1) for a in range(p)), [(1, 0)]):
        m0 = (-(zi * a + zj * b)) % p
        for lam in (1, nonsq):
            vals = [((m0 + c[0] * a + c[1] * b) * lam) % p for c in others]
            if not all(isq[v] for v in vals):
                continue
            base = {c: sqrt[v] for c, v in zip(others, vals)}
            base[z] = 0
            for signs in itertools.product((1, -1), repeat=8):
                r = {z: 0}
                for c, s in zip(others, signs):
                    r[c] = base[c] if s == 1 else p - base[c]
                ok = True
                for L, t in zip(PROG, tbits):
                    g = (2 * r[L[1]] + r[L[0]] + r[L[2]]) % p
                    if t:
                        g = g * inv2 % p
                    if not isq[g]:
                        ok = False
                        break
                if ok:
                    count += 1
                    yield r, isq
                    if count >= maxboards:
                        return

if __name__ == "__main__":
    zname = sys.argv[1]
    lo, hi = int(sys.argv[2]), int(sys.argv[3])
    cls = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    modulus = int(sys.argv[5]) if len(sys.argv) > 5 else 8
    z = next(c for c, n in NAME.items() if n == zname)
    tot = {NAME[c]: [0, 0] for c in CELLS if c != z}
    nb = 0
    used = 0
    for p in primes_in(lo, hi, lambda n: n % modulus == cls):
        k = 0
        for r, isq in stratum(p, z):
            k += 1
            for c in CELLS:
                if c != z:
                    tot[NAME[c]][0 if isq[r[c]] else 1] += 1
        nb += k
        used += 1
        if k:
            print(f"  p={p}: {k} signed boards", flush=True)
    print(f"stratum p|{zname}, primes = {cls} mod {modulus} in [{lo},{hi}): {used} primes, {nb} signed boards")
    print("  residue/nonresidue counts per root:", tot)
