# Search: centre cross (row 0 and column 0 full: m=e^2, m+-D, m+-S squares) with sf(S)=sf(D), plus extra square
# cells among the four corners m+-S+-D. Steps come from e^2 = X^2+Y^2, step 2XY. Usage: python3 six_search.py E
import sys
from math import gcd, isqrt
E = int(sys.argv[1]); steps = {}
u = 2
while u * u < E:
    for v in range(1, u):
        if (u - v) % 2 == 0 or gcd(u, v) != 1: continue
        c = u * u + v * v
        if c > E: break
        a, b = u * u - v * v, 2 * u * v
        for k in range(1, E // c + 1):
            steps.setdefault(k * c, []).append(2 * (k * a) * (k * b))
    u += 1
issq = lambda n: n >= 0 and isqrt(n) ** 2 == n
crosses = coinc = 0; hits = []
for e, st in steps.items():
    if len(st) < 2: continue
    m = e * e
    for x in range(len(st)):
        for y in range(x + 1, len(st)):
            D, S = st[x], st[y]
            crosses += 1
            if not issq(D * S): continue
            if gcd(gcd(m, S), D) != 1: continue
            coinc += 1
            corners = [(i, j) for i in (-1, 1) for j in (-1, 1) if issq(m + i * S + j * D)]
            if corners: hits.append((e, m, S, D, corners))
print('E', E, 'centre crosses', crosses, 'primitive coincident crosses', coinc, 'with a square corner', len(hits))
for h in hits[:10]: print(h)
