# Mechanism A test: is there ANY isogeny or mod-3/5/7 congruence, forced on the whole surface X,
# between two of the "natural" elliptic curves attached to a point P=(m:a:b)?
# Natural curves: for a multiple point Q of the line arrangement, the line PQ meets the other lines in
# marked points; every 4-subset S of {Q} u {marked points} gives the Legendre curve E_{Q,S}(P).
# A congruence E[n] ~ E'[n] valid identically on X forces a_l(E(P))^2 = a_l(E'(P))^2 mod n for every
# F_l-point P of X (all nine entries nonzero squares mod l).  We sample such points and hash.
import sys, random, itertools
import numpy as np
from collections import defaultdict

USE13 = len(sys.argv) > 1 and sys.argv[1] == "13"
PRIMES = [int(x) for x in sys.argv[2].split(",")] if len(sys.argv) > 2 else [4003, 4007, 4013, 4019]
NPTS = int(sys.argv[3]) if len(sys.argv) > 3 else 10
random.seed(20261202)

entries = [(1, i, j) for i in (-1, 0, 1) for j in (-1, 0, 1)]
collisions = [(0, 1, 0), (0, 0, 1), (0, 1, 1), (0, 1, -1)]
lines = entries + (collisions if USE13 else [])
names = [f"L{i:+d}{j:+d}" for (_, i, j) in entries] + (["a", "b", "a+b", "a-b"] if USE13 else [])

def cross(u, v):
    return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])
def norm(p):
    from math import gcd
    g = gcd(gcd(abs(p[0]), abs(p[1])), abs(p[2]))
    p = tuple(x//g for x in p)
    for x in p:
        if x != 0:
            return p if x > 0 else tuple(-y for y in p)
dot = lambda L, p: L[0]*p[0] + L[1]*p[1] + L[2]*p[2]

pts = defaultdict(set)
for i, j in itertools.combinations(range(len(lines)), 2):
    q = norm(cross(lines[i], lines[j]))
    pts[q].update((i, j))
Qs = sorted(pts)
print(f"arrangement: {len(lines)} lines, {len(Qs)} multiple points, multiplicities:",
      sorted(defaultdict(int, {}).items()) or
      {k: sum(1 for q in Qs if len(pts[q]) == k) for k in sorted({len(pts[q]) for q in Qs})})

# curve list: (Q index, 4-subset of marks), marks = -1 (the point Q, t=infinity) or line index not through Q
curves = []
for qi, q in enumerate(Qs):
    marks = [-1] + [k for k in range(len(lines)) if k not in pts[q]]
    for S in itertools.combinations(marks, 4):
        curves.append((qi, S))
print("number of natural curves:", len(curves))

def chi_table(l):
    chi = -np.ones(l, dtype=np.int64); chi[0] = 0
    sq = (np.arange(1, l, dtype=np.int64)**2) % l
    chi[sq] = 1
    return chi

def ap_sq_for_j(l, chi, lam_list):
    # a_l(E_lambda) for many lambda at once (chunked)
    x = np.arange(l, dtype=np.int64); base = (x*(x-1)) % l
    out = {}
    lam_arr = np.array(lam_list, dtype=np.int64)
    for s in range(0, len(lam_arr), 256):
        ch = lam_arr[s:s+256]
        vals = (base[None, :] * ((x[None, :] - ch[:, None]) % l)) % l
        a = -chi[vals].sum(axis=1)
        for lam, aa in zip(ch.tolist(), a.tolist()):
            out[lam] = aa
    return out

columns = []          # per test: list over curves of a_l (with a fixed Legendre sign convention)
tests = []
for l in PRIMES:
    chi = chi_table(l); inv = lambda z: pow(z, l-2, l)
    got = 0; tries = 0
    while got < NPTS and tries < 10**7:
        tries += 1
        P = (1, random.randrange(1, l), random.randrange(1, l))
        if any(chi[dot(L, P) % l] != 1 for L in entries): continue
        # marked values on each line PQ:  t_L = -L(P)/L(Q)
        lam_of_curve = []; ok = True
        tv_cache = {}
        for qi, q in enumerate(Qs):
            tv = {}
            for k in range(len(lines)):
                if k in pts[q]: continue
                tv[k] = (-dot(lines[k], P) * inv(dot(lines[k], q) % l)) % l
            vals = list(tv.values())
            if len(set(vals)) < len(vals): ok = False; break
            tv_cache[qi] = tv
        if not ok: continue
        for (qi, S) in curves:
            tv = tv_cache[qi]
            if S[0] == -1:
                t1, t2, t3 = tv[S[1]], tv[S[2]], tv[S[3]]
                lam = ((t3 - t1) * inv((t2 - t1) % l)) % l          # (t1,t2,t3,inf) -> (0,1,lam,inf)
            else:
                t1, t2, t3, t4 = (tv[s] for s in S)
                lam = ((t3 - t1) * (t2 - t4) % l) * inv(((t2 - t1) * (t3 - t4)) % l) % l
            lam_of_curve.append(lam)
        amap = ap_sq_for_j(l, chi, sorted(set(lam_of_curve)))
        columns.append([amap[lam] for lam in lam_of_curve]); tests.append((l, P)); got += 1
    print(f"l={l}: {got} generic F_l-points of X used ({tries} random triples tried)")

M = np.array(columns, dtype=np.int64).T      # curves x tests
print("matrix", M.shape)
def classes(key):
    d = defaultdict(list)
    for c in range(M.shape[0]): d[key(M[c])].append(c)
    return d
exact = classes(lambda r: tuple((r*r).tolist()))
print("classes up to twist/isogeny (a_l^2 equal at every test):", len(exact))
sizes = defaultdict(int)
for v in exact.values(): sizes[len(v)] += 1
print("  class sizes:", dict(sorted(sizes.items())))
cls_of = {}
for ci, (k, v) in enumerate(exact.items()):
    for c in v: cls_of[c] = ci
for n in (3, 5, 7, 9, 16):
    cong = classes(lambda r: tuple(((r*r) % n).tolist()))
    merged = [v for v in cong.values() if len({cls_of[c] for c in v}) > 1]
    print(f"mod {n}: {len(cong)} classes; classes merging distinct exact classes: {len(merged)}")
    for v in merged[:5]:
        reps = {}
        for c in v: reps.setdefault(cls_of[c], c)
        print("   ", [(Qs[curves[c][0]], [names[s] if s >= 0 else 'Q' for s in curves[c][1]]) for c in reps.values()][:4])
# describe the exact classes containing curves from more than one base point Q (points accumulate on one curve)
multi = [v for v in exact.values() if len({curves[c][0] for c in v}) > 1]
print("exact classes meeting more than one pencil:", len(multi), " largest number of pencils in one class:",
      max((len({curves[c][0] for c in v}) for v in exact.values()), default=0))
big = sorted(exact.values(), key=lambda v: -len({curves[c][0] for c in v}))[:6]
for v in big:
    print("  pencils:", len({curves[c][0] for c in v}), "curves:", len(v), "example:",
          [(Qs[curves[c][0]], [names[s] if s >= 0 else 'Q' for s in curves[c][1]]) for c in v[:3]])
