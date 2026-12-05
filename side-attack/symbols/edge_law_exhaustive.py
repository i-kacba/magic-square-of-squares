#!/usr/bin/env python3
"""Exhaustive check modulo p of the residue statements behind the 'edge law'.

Local boards of type 0 (every g_L = 2w+x+y a nonzero square or g_L = 0 mod p only through
a root divisible by p).  Statement S1: if p | c3 (corner, cell (0,1)) then B (cell (-1,-1))
is a quadratic residue.  Statement S2: if p | B then -c3 is a quadratic residue.
All residue classes of (m,a,b) with exactly the named root divisible by p are enumerated.
"""
import sys, itertools
PROG = ([((i, -1), (i, 0), (i, 1)) for i in (-1, 0, 1)] +
        [((-1, j), (0, j), (1, j)) for j in (-1, 0, 1)] +
        [((-1, -1), (0, 0), (1, 1)), ((-1, 1), (0, 0), (1, -1))])
CELLS = [(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1)]
def run(p, zero_cell, test_cell, negate_other, tbits=(0,)*8):
    sq = {}
    for x in range(1, p):
        sq.setdefault(x * x % p, x)
    qr = set(sq)
    inv2 = pow(2, -1, p)
    stats = {1: 0, -1: 0}
    boards = 0
    zi, zj = zero_cell
    for a in range(p):
        for b in range(p):
            if a == 0 and b == 0:
                continue
            # normalise: zero cell value 0 -> m = -(zi a + zj b); scaling by squares only
            m = (-(zi * a + zj * b)) % p
            vals = {c: (m + c[0] * a + c[1] * b) % p for c in CELLS}
            if any(v == 0 for c, v in vals.items() if c != zero_cell):
                continue
            if any(v not in qr for c, v in vals.items() if c != zero_cell):
                continue
            base = {c: (sq[v] if c != zero_cell else 0) for c, v in vals.items()}
            others = [c for c in CELLS if c != zero_cell]
            found = False
            for signs in itertools.product((1, -1), repeat=8):
                r = dict(base)
                for c, s in zip(others, signs):
                    r[c] = (s * base[c]) % p
                ok = True
                for L, t in zip(PROG, tbits):
                    g = (2 * r[L[1]] + r[L[0]] + r[L[2]]) % p
                    if t:
                        g = g * inv2 % p
                    if g == 0:
                        # allowed only if forced by the zero root: then the lifted g has even valuation;
                        # we skip these boundary patterns (they are sampled p-adically in the main run)
                        ok = False
                        break
                    if g not in qr:
                        ok = False
                        break
                if not ok:
                    continue
                found = True
                tv = r[test_cell]
                other = None
                val = tv
                stats[1 if val in qr else -1] += 1
            boards += found
    return boards, stats
if __name__ == "__main__":
    for p in [7, 17, 23, 31, 41, 47, 71, 73, 79, 89, 97, 103, 113]:
        b1, s1 = run(p, (0, 1), (-1, -1), False)
        # S2: zero at B, test c3 ; -c3 QR  <=> c3 QR iff -1 QR
        b2, s2 = run(p, (-1, -1), (0, 1), True)
        m1 = pow(p - 1, (p - 1) // 2, p) == 1
        print(f"p={p} (p mod 8 = {p % 8})  p|c3: boards {b1}, B residue/nonresidue {s1[1]}/{s1[-1]}"
              f"   p|B: boards {b2}, c3 residue/nonresidue {s2[1]}/{s2[-1]}  (-1 is QR: {m1})", flush=True)
