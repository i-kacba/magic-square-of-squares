# Generate coincident-class configurations with (at least) one full row i and one full column j.
# Row i = scaled primitive progression R (step D), column j = scaled primitive progression C (step S),
# sharing the crossing cell m+iS+jD; R and C in the same congruent-number class n, so sf(S)=sf(D)=n.
# Usage: sage -python gen.py RMAX out.txt
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import *
from itertools import product

def progs(R):
    out = []
    for r in range(2, R):
        for s in range(1, r):
            if (r - s) % 2 == 0 or gcd(r, s) != 1: continue
            roots = (abs(r * r - 2 * r * s - s * s), r * r + s * s, r * r + 2 * r * s - s * s)
            step = 4 * r * s * (r * r - s * s)
            n, _ = sqfree(r * s * (r * r - s * s))
            out.append((n, roots, step, (r, s)))
    return out

def main():
    R = int(sys.argv[1]); outp = sys.argv[2]
    groups = {}
    for n, roots, step, rs in progs(R):
        groups.setdefault(n, []).append((roots, step, rs))
    seen = set(); rows = []
    for n, lst in groups.items():
        for (rR, dR, rsR), (rC, dC, rsC) in product(lst, lst):
            for i, j in product((-1, 0, 1), repeat=2):
                a, b = rR[j + 1], rC[i + 1]          # crossing roots in R (position j) and C (position i)
                g = gcd(a, b); lam, mu = b // g, a // g
                D = lam * lam * dR; S = mu * mu * dC
                if S == D: continue
                c = (lam * a) ** 2
                m = c - i * S - j * D
                if m == 0: continue
                # remove the largest common square factor
                f = gcd(gcd(abs(m), S), D)
                k2 = 1
                for p, e in factor(f).items(): k2 *= p ** (2 * (e // 2))
                m, S, D = m // k2, S // k2, D // k2
                key = (m, S, D)
                if key in seen: continue
                seen.add(key)
                rows.append((n, m, S, D, i, j, rsR, rsC))
    with open(outp, 'w') as fh:
        for r in rows:
            fh.write('%d %d %d %d %d %d %s %s\n' % (r[0], r[1], r[2], r[3], r[4], r[5],
                     '%d,%d' % r[6], '%d,%d' % r[7]))
    print('classes', len(groups), 'with >=2 progressions', sum(1 for v in groups.values() if len(v) > 1),
          'configs', len(rows))

main()
