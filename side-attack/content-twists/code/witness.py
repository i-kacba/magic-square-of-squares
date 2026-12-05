"""Explicit Brauer class behind an obstruction: find a subset Phi of the 224 coordinates
(a product of quaternion algebras (d, t_eps)) that is constant on each local set A_v of the
twist and sums to 1 over the places.  Linear algebra over F_2.

usage: witness.py p0 line
"""
import sys
from bm2 import bm_test
from bm import QUADS, EPS
from core import CELLS, LNAME

NC = 224


def solve(rows, rhs):
    """Solve rows * phi = rhs over F_2 (rows as int bitmasks over NC bits). Returns phi or None."""
    piv = []
    R = [(r, b) for r, b in zip(rows, rhs)]
    basis = []          # list of (row, rhs, pivotbit)
    for r, b in R:
        for (br, bb, pb) in basis:
            if (r >> pb) & 1:
                r ^= br; b ^= bb
        if r == 0:
            if b:
                return None
            continue
        pb = r.bit_length() - 1
        nb = []
        for (br, bb, pbb) in basis:
            if (br >> pb) & 1:
                br ^= r; bb ^= b
            nb.append((br, bb, pbb))
        basis = nb + [(r, b, pb)]
    phi = 0
    for (br, bb, pb) in basis:
        if bb:
            phi |= 1 << pb
    return phi


if __name__ == "__main__":
    p0, L = int(sys.argv[1]), int(sys.argv[2])
    ok, sets = bm_test({L: p0})
    rows, rhs = [], []
    base_sum = 0
    for name, A in sets:
        A = sorted(A)
        base_sum ^= A[0]
        for v in A[1:]:
            rows.append(A[0] ^ v); rhs.append(0)
    rows.append(base_sum); rhs.append(1)
    phi = solve(rows, rhs)
    if phi is None:
        print("no constant functional: no obstruction by a single product of these classes")
        sys.exit()
    # minimise support greedily over the solution coset is skipped; report the support
    sup = [k for k in range(NC) if (phi >> k) & 1]
    print("obstructing product of", len(sup), "classes:")
    for k in sup:
        qi, ei = divmod(k, 8)
        Sx, lam, d = QUADS[qi]
        print(f"  (d={d}, t = " + " + ".join(f"{l * e}*x{CELLS[i]}" for l, e, i in zip(lam, EPS[ei], Sx)) + ")")
    for name, A in sets:
        print(f"  place {name}: values of the product on A_v:", sorted({bin(v & phi).count('1') % 2 for v in A}))
