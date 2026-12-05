# Graph G on positive integers: x ~ y iff (x^2+y^2)/2 is a perfect square (x^2, y^2 are the ends of a 3-term AP of squares).
# A 3x3 magic square of squares <=> a K4 {h,b,f,d} in G whose perfect matching (hb|fd) has equal midpoints.
import sys
from math import gcd, isqrt
from collections import defaultdict
N = int(sys.argv[1])
adj = defaultdict(set)
p = 2
edges = 0
while True:
    if p*p - 2*p*(p-1) - (p-1)*(p-1) > N and p*p + 2*p - 1 > N and (p*p)//2 > N: break
    any_ok = False
    for q in range(1 + (p % 2), p, 2):
        if gcd(p, q) != 1: continue
        y0 = p*p + 2*p*q - q*q; x0 = abs(p*p - 2*p*q - q*q)
        if x0 == y0 or x0 == 0: continue
        lo, hi = min(x0, y0), max(x0, y0)
        if hi > N: continue
        any_ok = True
        k = 1
        while k*hi <= N:
            adj[k*lo].add(k*hi); adj[k*hi].add(k*lo); edges += 1; k += 1
    p += 1
    if p > 2*isqrt(N) + 5: break
# sanity: verify a sample of edges
for x in list(adj)[:2000]:
    for y in adj[x]:
        s = (x*x + y*y)//2; assert (x*x + y*y) % 2 == 0 and isqrt(s)**2 == s
tri = 0; ptri = 0; prim_tri = []; k4 = []; seven = []
for x in sorted(adj):
    ax = {y for y in adj[x] if y > x}
    for y in ax:
        cxy = ax & adj[y]
        for z in cxy:
            if z <= y: continue
            tri += 1
            if gcd(gcd(x, y), z) == 1:
                ptri += 1
                if len(prim_tri) < 4: prim_tri.append((x, y, z))
                for (u, v, t) in ((x, y, z), (x, z, y), (y, z, x)):
                    d2 = u*u + v*v - t*t
                    if d2 > 0 and isqrt(d2)**2 == d2 and isqrt(d2) not in (u, v, t): seven.append((u, v, t, isqrt(d2)))
            for w in cxy & adj[z]:
                if w > z:
                    k4.append((x, y, z, w))
print(f"N={N} edges={edges} triangles={tri} primitive_triangles={ptri} K4={len(k4)} triangles_with_square_4th_parallelogram_vertex={len(seven)}"); print("square 4th vertex examples:", seven[:6])
print("first primitive triangles:", prim_tri)
for c in k4[:20]:
    x, y, z, w = c
    sq = [v*v for v in c]
    bal = (sq[0]+sq[1] == sq[2]+sq[3]) or (sq[0]+sq[2] == sq[1]+sq[3]) or (sq[0]+sq[3] == sq[1]+sq[2])
    print("K4:", c, "gcd", gcd(gcd(x, y), gcd(z, w)), "balanced matching (=> magic square):", bal)
