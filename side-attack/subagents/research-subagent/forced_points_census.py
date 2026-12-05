# Mechanism B test: how many "forced" rational points can ONE natural elliptic curve carry?
# Curve E_{Q,S}(P): double cover of the line PQ (Q a multiple point of the nine entry lines) branched at
# the points where the lines of S meet PQ (plus Q itself when |S| = 3).  A point P' = alpha*P + beta(P)*Q
# of that line (beta a linear form with small integer coefficients) is a forced rational point when
# every form L(P'), L in S, is a rational multiple of an entry form (or the forms pair up) and the
# constants multiply to a square.  We enumerate all such P' and report the maximum per curve.
import itertools, sys
from fractions import Fraction as F
from math import gcd, isqrt
from collections import defaultdict

R = int(sys.argv[1]) if len(sys.argv) > 1 else 4
entries = [(1, i, j) for i in (-1, 0, 1) for j in (-1, 0, 1)]
name = {e: f"L{e[1]:+d}{e[2]:+d}" for e in entries}
def cross(u, v): return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])
def prim(p):
    g = gcd(gcd(abs(p[0]), abs(p[1])), abs(p[2]))
    if g == 0: return None, 0
    q = tuple(x//g for x in p); s = 1
    for x in q:
        if x != 0:
            if x < 0: q = tuple(-y for y in q); s = -1
            break
    return q, s*g
dot = lambda L, p: sum(x*y for x, y in zip(L, p))
def is_sq(fr):
    if fr <= 0: return False
    n, d = fr.numerator, fr.denominator
    return isqrt(n)**2 == n and isqrt(d)**2 == d

pts = defaultdict(set)
for L1, L2 in itertools.combinations(entries, 2):
    q, _ = prim(cross(L1, L2)); pts[q].update((L1, L2))
eset = set(entries)
results = {}
for Q, thru in sorted(pts.items()):
    others = [L for L in entries if L not in thru]
    cands = []
    for alpha in (1, 2, 3, 4):   # P' is projective: (alpha,beta) ~ (-alpha,-beta)
        for beta in itertools.product(range(-R, R+1), repeat=3):
            if gcd(gcd(abs(alpha), abs(beta[0])), gcd(abs(beta[1]), abs(beta[2]))) != 1: continue
            cands.append((alpha, beta))
    # form L(P') = alpha*L + L(Q)*beta
    table = {}
    for (alpha, beta) in cands:
        row = {}
        for L in others:
            lq = dot(L, Q)
            row[L] = prim(tuple(alpha*L[k] + lq*beta[k] for k in range(3)))
        table[(alpha, beta)] = row
    for size in (3, 4):
        for S in itertools.combinations(others, size):
            found = set()
            for (alpha, beta), row in table.items():
                cnt = defaultdict(int); const = F(1); bad = False
                for L in S:
                    v, c = row[L]
                    if v is None: bad = True; break
                    cnt[v] += 1; const *= c
                if bad: continue
                if any(n % 2 and v not in eset for v, n in cnt.items()): continue
                if size == 3: const *= alpha
                if not is_sq(const): continue
                found.add((alpha, beta))
            results[(Q, S)] = found
best = sorted(results.items(), key=lambda kv: -len(kv[1]))
hist = defaultdict(int)
for k, v in results.items(): hist[len(v)] += 1
print(f"coefficient box R={R}; curves examined: {len(results)}")
print("histogram  #forced points (incl. P itself, +-y counted once) -> #curves:", dict(sorted(hist.items())))
for (Q, S), found in best[:8]:
    print(f"Q={Q} S={[name[L] for L in S]}{' + Q' if len(S)==3 else ''}: {len(found)} points")
    for (alpha, beta) in sorted(found)[:14]:
        print(f"     P' = {alpha}*P + ({beta[0]}m{beta[1]:+d}a{beta[2]:+d}b)*Q")
