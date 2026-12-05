# Orbifold Chern numbers of (P^2, 1/2 * sum of chosen lines) for sub-arrangements of the 13 lines
# {m, a, b, m+-a, m+-b, a+-b, m+-a+-b} (= all lines of P^2(F_3) lifted to Q). Weight 2 on every chosen line.
# c1^2 = (k/2-3)^2 ; c2 = e(P^2 - A) + 1/2 e(A - pts) + sum_pts w,  w = 1/4, 1/16, 0 for multiplicity 2, 3, 4.
# c1^2 = 3 c2 : ball quotient (Miyaoka-Yau equality);  c1^2 = 2 c2 : bidisc-type proportionality.
from fractions import Fraction as F
from itertools import combinations
from math import gcd
names = {(1,0,0):'m',(0,1,0):'a',(0,0,1):'b',(1,1,0):'m+a',(1,-1,0):'m-a',(1,0,1):'m+b',(1,0,-1):'m-b',
         (0,1,1):'a+b',(0,1,-1):'a-b',(1,1,1):'m+a+b',(1,1,-1):'m+a-b',(1,-1,1):'m-a+b',(1,-1,-1):'m-a-b'}
L = list(names); entry = [l for l in L if l[0] != 0]
def cross(u, v): return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])
def norm(p):
    g = gcd(gcd(abs(p[0]), abs(p[1])), abs(p[2])); p = tuple(x//g for x in p)
    for x in p:
        if x: return p if x > 0 else tuple(-y for y in p)
def chern(S):
    pts = {}
    for u, v in combinations(S, 2):
        p = norm(cross(u, v)); pts.setdefault(p, set()).update((u, v))
    w = {2: F(1,4), 3: F(1,16), 4: F(0)}
    if any(len(s) > 4 for s in pts.values()): return None
    eA_open = sum(2 - sum(1 for s in pts.values() if l in s) for l in S)
    eA = eA_open + len(pts)
    c2 = (3 - eA) + F(eA_open, 2) + sum(w[len(s)] for s in pts.values())
    c1 = (F(len(S), 2) - 3)**2
    mult = sorted(len(s) for s in pts.values())
    return c1, c2, (mult.count(2), mult.count(3), mult.count(4))
def show(S, tag):
    c1, c2, t = chern(S)
    print(f"{tag}: k={len(S)} (t2,t3,t4)={t} c1^2={c1} c2={c2} ratio={float(c1/c2) if c2 else 'inf':.4}")
show(entry, "nine entry lines (magic square)")
show(L, "all 13 lines")
show([(1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,0,1),(1,1,1)], "perfect cuboid (7 lines)")
hits = {}
for k in range(6, 14):
    for S in combinations(L, k):
        r = chern(S)
        if r is None: continue
        c1, c2, t = r
        if k > 6 and c2 > 0 and c1 in (2*c2, 3*c2):
            key = (k, t, '3' if c1 == 3*c2 else '2', sum(1 for l in S if l[0] == 0))
            hits.setdefault(key, []).append(S)
print("proportional sub-arrangements, grouped by (k, (t2,t3,t4), ratio, #collision lines used): count, example")
for key in sorted(hits):
    print(key, len(hits[key]), [names[l] for l in hits[key][0]])
best = None
for k in range(7, 10):
    for S in combinations(entry, k):
        c1, c2, t = chern(S)
        if c2 > 0:
            r = c1/c2
            if best is None or r > best[0]: best = (r, [names[l] for l in S], t)
print("largest ratio among sub-arrangements of the nine entry lines:", float(best[0]), best[1], best[2])
