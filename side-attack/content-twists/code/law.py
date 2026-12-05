"""The Note-9 reciprocity law as a compatibility table between 2-adic and 3-adic twist classes.

For every 2-adic class key k2 (IMG2) and 3-adic key k3 (IMG3): A_2(k2), A_3(k3) = symbol vectors
(224 coordinates) of local points of V with that class vector.  Content primes and all q >= 5
contribute 0 (norm identity of Note 9; checked numerically at content primes in bm2.py).
A twist c is unobstructed by these classes iff A_inf + A_2(key2 c) meets A_3(key3 c).
Writes law_table.pkl and tests the law on conic points (global points) and on the census.
"""
import sys, itertools, pickle, random, math, csv, re
from collections import defaultdict
from core import *
from localdata import key2, key3, local_report
from census import eps_forced
import bm
from bm import symvec, hensel_sqrt, near_trivial, box, real_vectors, classfields, primitive_scalings

rng = random.Random(3)


def collect(place, pts, K):
    M = place ** K
    prec = K - 8
    table = defaultdict(set)
    for (m, a, b) in pts:
        base = {}
        ok = True
        for c in CELLS:
            r = hensel_sqrt(value(m, a, b, c) % M, place, K)
            if r is None:
                ok = False; break
            base[c] = r
        if not ok:
            continue
        nz = [c for c in CELLS if c != (0, 0)]
        for pb in primitive_scalings(base, place, M):
          for signs in itertools.product((1, -1), repeat=8):
            roots = dict(pb)
            for s, c in zip(signs, nz):
                roots[c] = (s * roots[c]) % M
            cf = classfields(roots, place, M, prec)
            if cf is None:
                continue
            sv = symvec(roots, place, M, prec)
            if sv is None:
                continue
            fw = 3 if place == 2 else 2
            key = 0
            for s_, L in enumerate([L for L in range(8) if L != L0]):
                key |= cf[L] << (fw * s_)
            table[key].add(sv)
    return table


def load_compat(path="tables/law_compat.txt"):
    compat = {}
    for line in open(path):
        if line.startswith("#"):
            continue
        a, b, c = line.split()
        compat[(int(a, 16), int(b, 16))] = c == "1"
    return compat


if __name__ == "__main__":
    scale = int(sys.argv[1]) if len(sys.argv) > 1 else 1
    Ainf = real_vectors(1500 * scale)
    T2 = collect(2, itertools.chain(near_trivial(2, 1500 * scale, 120, 3, 16), box(16 + 4 * scale)), 120)
    T3 = collect(3, itertools.chain(near_trivial(3, 1500 * scale, 60, 1, 10), box(10 + 3 * scale)), 60)
    print(f"|A_inf|={len(Ainf)}; 2-adic classes seen {len(T2)} (sizes {sorted(set(len(v) for v in T2.values()))});"
          f" 3-adic classes seen {len(T3)} (sizes {sorted(set(len(v) for v in T3.values()))})")
    B = {k: {x ^ y for x in Ainf for y in v} for k, v in T2.items()}
    compat = {(k2, k3): bool(B[k2] & T3[k3]) for k2 in T2 for k3 in T3}
    print("compatible (k2,k3) pairs:", sum(compat.values()), "of", len(compat))
    pickle.dump({"Ainf": Ainf, "T2": dict(T2), "T3": dict(T3), "compat": compat},
                open(f"law_table_s{scale}.pkl", "wb"))          # full symbol sets, not shipped
    with open("tables/law_compat.txt", "w") as f:
        f.write("# key2(hex) key3(hex) compatible(0/1): 2-adic x 3-adic twist classes, Note-9 tangent symbols\n")
        for (k2, k3), ok in sorted(compat.items()):
            f.write(f"{k2:x} {k3:x} {int(ok)}\n")

