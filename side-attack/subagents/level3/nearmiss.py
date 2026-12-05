"""All grids with square centre e^2 (e <= LIMIT, gcd(e,6)=1) having >= 7 square
cells and >= 2 full central lines; check every F2 consequence of the chi_12
progression lemma (with line contents)."""
import math
import sys
from collections import Counter

import grids as G


MINSQ = 7


def main(limit):
    spf = G.spf_sieve(limit)
    seen = set()
    shapes = Counter()
    checks = Counter()
    examples = []
    for e in range(5, limit + 1, 2):
        if e % 3 == 0:
            continue
        reps = G.two_e2_reps(e, spf)
        if len(reps) < 2:
            continue
        D = set()
        for x, y in reps:
            d = (y * y - x * x) // 2
            D.add(d)
            D.add(-d)
        Dl = sorted(D)
        # central directions: a (row W,Ea), b (col S,N), a+b (C,A), b-a (D,B)
        for d in Dl:
            for dd in Dl:
                for (p, q) in ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)):
                    sol = solve(p, d, q, dd)
                    if sol is None:
                        continue
                    a, b = sol
                    if a <= 0 or b <= 0 or a == b:
                        continue
                    key = (e, a, b)
                    if key in seen:
                        continue
                    seen.add(key)
                    g = G.grid(e * e, a, b)
                    roots = {c: G.isqrt_exact(v) for c, v in g.items()}
                    nsq = sum(r is not None for r in roots.values())
                    if nsq < MINSQ:
                        continue
                    shape = "".join(sorted(G.NAME[c] for c in G.CELLS if roots[c] is None))
                    shapes[shape] += 1
                    if len(examples) < 12:
                        examples.append((e, a, b, shape))
                    for res in consequences(roots):
                        checks[res] += 1
    print(f"e <= {limit}: grids with >=7 squares (non-square cells listed):")
    for s, n in shapes.most_common():
        print(f"  non-squares {s or '(none)'}: {n}")
    print("  examples:", examples)
    print("  consequence checks (holds, #cells, primitive-lines):", dict(checks))


def solve(p, d, q, dd):
    # value of direction k in terms of (a, b): k=0 -> a, 1 -> b, 2 -> a+b, 3 -> b-a
    rows = {0: (1, 0), 1: (0, 1), 2: (1, 1), 3: (-1, 1)}
    (a1, b1), (a2, b2) = rows[p], rows[q]
    det = a1 * b2 - a2 * b1
    if det == 0:
        return None
    a_num = d * b2 - dd * b1
    b_num = a1 * dd - a2 * d
    if a_num % det or b_num % det:
        return None
    return a_num // det, b_num // det


def consequences(roots):
    full = [L for L in G.prog_lines() if all(roots[c] is not None for c in L)]
    out = []
    for mask in range(1, 1 << len(full)):
        cnt = Counter()
        pred = 1
        prim = True
        for k, L in enumerate(full):
            if mask >> k & 1:
                cnt.update(L)
                x, w, y = (roots[c] for c in L)
                g = math.gcd(math.gcd(x, w), y)
                prim &= g == 1
                pred *= G.chi12(g)
        odd = [c for c, n in cnt.items() if n % 2]
        if 1 <= len(odd) <= 2:
            val = 1
            for c in odd:
                val *= G.chi12(roots[c])
            out.append((val == pred, len(odd), prim))
    return out


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 20000)
