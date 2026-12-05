#!/usr/bin/env python3
"""Stratum-complete sampler for the reciprocity test on the quasi-etale cover.

Fixes the defect of hilbert_laws2.py: for small primes many strata of local boards are empty
(e.g. 'p divides a corner root' needs p = 1 mod 8 and about 2^-15 p points), so the span W was
undersampled and produced false laws.  Here every stratum is enumerated on its own:

  codimension 1: one of the 17 forms (9 cells, 8 difference lines) vanishes mod p; all points
                 of the line are scanned with table look-ups, accepted boards are lifted p-adically;
  codimension 2: two forms vanish mod p (a point of P^2 with small coordinates).

  hl4.py sample TYPEBITS OUT p1 p2 ...      write a basis of the span of symbol vectors
  hl4.py test TYPEBITS OUT1 OUT2 ...        merge bases, sample 2, 3, infinity, report
"""
import sys, random, itertools, math, pickle, time
from hilbert_laws import Span, row_from_bilinear, row_real
import hilbert_laws2 as H

CELLS = H.CELLS
PROG = H.PROG
IDX = {c: k for k, c in enumerate(CELLS)}
LIDX = [(IDX[L[0]], IDX[L[1]], IDX[L[2]]) for L in PROG]
CELL_FORMS = [(1, i, j) for (i, j) in CELLS]
LINE_FORMS = [(0, 1, 0), (0, 0, 1), (0, 1, 1), (0, 1, -1), (0, 2, 1), (0, 2, -1), (0, 1, 2), (0, 1, -2)]
FORMS = [("cell", f) for f in CELL_FORMS] + [("line", f) for f in LINE_FORMS]
NGEN = H.NGEN
UPPER = H.UPPER


class Prime:
    def __init__(self, p, K):
        self.p = p
        self.K = K
        self.P = p ** K
        self.isq = bytearray(p)
        self.sqrt = [0] * p
        for x in range(1, (p + 1) // 2):
            s = x * x % p
            self.isq[s] = 1
            self.sqrt[s] = x
        self.nonsq = next(x for x in range(2, p) if not self.isq[x])
        self.inv2 = pow(2, -1, self.P)

    def val_unit(self, x, prec):
        p = self.p
        x %= p ** prec
        if x == 0:
            return None
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        if v > prec - 2:
            return None
        return v, x

    def usqrt(self, u, k):
        """sqrt of a unit residue-square u modulo p^k."""
        p = self.p
        x = self.sqrt[u % p]
        mod = p
        while mod < p ** k:
            mod = min(mod * mod, p ** k)
            x = (x + u * pow(x, -1, mod)) * pow(2, -1, mod) % mod
        return x


def signed_boards(pr, vec, tbits, rng, maxpat=4):
    """All p-adic data for a lifted (m,a,b): yield (roots list in CELLS order, rho list, prec)."""
    p, K, P = pr.p, pr.K, pr.P
    m, a, b = vec
    base = []
    minprec = K
    for (i, j) in CELLS:
        n = (m + i * a + j * b) % P
        vu = pr.val_unit(n, K)
        if vu is None:
            return
        v, u = vu
        if v & 1 or not pr.isq[u % p]:
            return
        base.append(p ** (v // 2) * pr.usqrt(u % p ** (K - v), K - v))
        minprec = min(minprec, K - v + v // 2)
    # primitive progressions: no line with all three roots divisible by p
    for (x, w, y) in LIDX:
        if base[x] % p == 0 and base[w] % p == 0 and base[y] % p == 0:
            return
    prec = minprec - 1
    pats = list(range(512))
    rng.shuffle(pats)
    found = 0
    inv2 = pr.inv2
    for pat in pats:
        sr = [(-base[k] if (pat >> k) & 1 else base[k]) for k in range(9)]
        rho = []
        good = True
        for (x, w, y), t in zip(LIDX, tbits):
            g = 2 * sr[w] + sr[x] + sr[y]
            if t:
                g = g * inv2
            vu = pr.val_unit(g, prec)
            if vu is None:
                good = False
                break
            v, u = vu
            if v & 1 or not pr.isq[u % p]:
                good = False
                break
            kk = prec - v
            if kk < 3:
                good = False
                break
            rho.append(p ** (v // 2) * pr.usqrt(u % p ** kk, kk))
        if good:
            found += 1
            yield sr, rho, prec - 3
            if found >= maxpat:
                return


def make_row(pr, sr, rho, prec, rng):
    p = pr.p
    roots = {c: sr[k] for k, c in enumerate(CELLS)}
    rho2 = [(x if rng.random() < 0.5 else -x) for x in rho]
    vals = H.gen_values(roots, rho2)
    A = X = 0
    for k, x in enumerate(vals):
        vu = pr.val_unit(x, prec)
        if vu is None:
            return None
        v, u = vu
        if v & 1:
            A |= 1 << k
        if not pr.isq[u % p]:
            X |= 1 << k
    return row_from_bilinear(NGEN, A, X, p % 4 == 3, UPPER)


def lift_one(pr, res, form, kind, rng):
    """Random lift of a residue point with exact valuation of one form."""
    p, P, K = pr.p, pr.P, pr.K
    vec = [(r + p * rng.randrange(P // p)) % P for r in res]
    v = rng.choice([2, 2, 4]) if kind == "cell" else rng.choice([1, 1, 2, 2, 3])
    unit = rng.randrange(1, P)
    while unit % p == 0:
        unit = rng.randrange(1, P)
    cur = sum(f * x for f, x in zip(form, vec)) % P
    t = 0 if form[0] else (1 if form[1] % p else 2)
    vec[t] = (vec[t] + (p ** v * unit - cur) * pow(form[t], -1, P)) % P
    return vec


def lift_two(pr, res, f, kf, g, kg, rng):
    p, P, K = pr.p, pr.P, pr.K
    vec = [(r + p * rng.randrange(P // p)) % P for r in res]
    tg = []
    for kind in (kf, kg):
        v = rng.choice([2, 2, 4]) if kind == "cell" else rng.choice([1, 1, 2, 2, 3])
        unit = rng.randrange(1, P)
        while unit % p == 0:
            unit = rng.randrange(1, P)
        tg.append(p ** v * unit % P)
    pairs = [(s, t) for s in range(3) for t in range(s + 1, 3) if (f[s] * g[t] - f[t] * g[s]) % p]
    if not pairs:
        return None
    s, t = rng.choice(pairs)
    r = 3 - s - t
    det = (f[s] * g[t] - f[t] * g[s]) % P
    inv = pow(det, -1, P)
    c1 = (tg[0] - f[r] * vec[r]) % P
    c2 = (tg[1] - g[r] * vec[r]) % P
    vec[s] = (c1 * g[t] - c2 * f[t]) * inv % P
    vec[t] = (f[s] * c2 - g[s] * c1) * inv % P
    return vec


def sample_prime(p, tbits, rng, W, stats, cap1=10, lifts2=4):
    K = 12
    pr = Prime(p, K)
    isq = pr.isq
    one_mod_8 = p % 8 == 1
    # ---- codimension 1
    for fi, (kind, form) in enumerate(FORMS):
        if kind == "cell":
            i, j = form[1], form[2]
            def point(s, t):
                return ((-i * s - j * t) % p, s % p, t % p)
        else:
            al, be = form[1], form[2]
            def point(s, t):
                return (s % p, (t * be) % p, (-t * al) % p)
        got = 0
        start = rng.randrange(p)
        scanned = 0
        params = itertools.chain(((1, (start + k) % p) for k in range(p)), [(0, 1)])
        if kind == "line":
            params = itertools.chain((((start + k) % p, 1) for k in range(p)), [(1, 0)])
        for (s, t) in params:
            if kind == "cell":
                res0 = point(s, t) if (s, t) != (0, 1) else point(0, 1)
            else:
                res0 = point(s, t)
            scanned += 1
            for lam in (1, pr.nonsq):
                res = tuple(x * lam % p for x in res0)
                m, a, b = res
                ok = True
                nz = 0
                for (ci, cj) in CELLS:
                    n = (m + ci * a + cj * b) % p
                    if n == 0:
                        nz += 1
                    elif not isq[n]:
                        ok = False
                        break
                if not ok:
                    continue
                if kind == "cell" and nz != 1:
                    continue
                if kind == "line" and nz != 0:
                    continue
                if kind == "cell":
                    # residue-level sign search (all roots but one are nonzero and distinct lines are units)
                    zc = IDX[(form[1], form[2])]
                    base = [pr.sqrt[(m + ci * a + cj * b) % p] for (ci, cj) in CELLS]
                    if one_mod_8:
                        # sign independent away from g = 0: test the all-plus pattern
                        bad = False
                        for (x, w, y), tb in zip(LIDX, tbits):
                            g = (2 * base[w] + base[x] + base[y]) % p
                            if g == 0:
                                g = (2 * base[w] + base[x] - base[y]) % p
                                g = g * ((p + 1) // 2) % p  # g(+,-) = 2 g(+,+) * square
                            if tb:
                                g = g * ((p + 1) // 2) % p
                            if not isq[g]:
                                bad = True
                                break
                        if bad:
                            continue
                hit = False
                for _ in range(2):
                    vec = lift_one(pr, res, form, kind, rng)
                    for sr, rho, prec in signed_boards(pr, vec, tbits, rng):
                        row = make_row(pr, sr, rho, prec, rng)
                        if row is not None:
                            hit = True
                            if row:
                                W.add(row)
                if hit:
                    got += 1
            if got >= cap1 or (scanned > 20000 and got == 0 and not one_mod_8):
                break
        stats[("c1", fi, p % 24)] = stats.get(("c1", fi, p % 24), 0) + got
    # ---- codimension 2
    for (fi, (kf, f)), (gi, (kg, g)) in itertools.combinations(enumerate(FORMS), 2):
        pt = (f[1] * g[2] - f[2] * g[1], f[2] * g[0] - f[0] * g[2], f[0] * g[1] - f[1] * g[0])
        if all(x % p == 0 for x in pt):
            continue
        got = 0
        for lam in (1, pr.nonsq):
            res = tuple(x * lam % p for x in pt)
            m, a, b = res
            ok = True
            for (ci, cj) in CELLS:
                n = (m + ci * a + cj * b) % p
                if n and not isq[n]:
                    ok = False
                    break
            if not ok:
                continue
            for _ in range(lifts2):
                vec = lift_two(pr, res, f, kf, g, kg, rng)
                if vec is None:
                    break
                for sr, rho, prec in signed_boards(pr, vec, tbits, rng):
                    row = make_row(pr, sr, rho, prec, rng)
                    if row is not None:
                        got += 1
                        if row:
                            W.add(row)
        if got:
            stats[("c2", fi, gi)] = stats.get(("c2", fi, gi), 0) + 1


def cmd_sample(tstr, out, primes):
    tbits = tuple(int(c) for c in tstr)
    rng = random.Random(hash((tstr, tuple(primes))) & 0xFFFFFFFF)
    W = Span()
    stats = {}
    t0 = time.time()
    for p in primes:
        before = W.rank()
        sample_prime(p, tbits, rng, W, stats)
        print(f"type {tstr} p={p} (mod 24: {p % 24}) rank {before} -> {W.rank()}  [{time.time()-t0:.0f}s]", flush=True)
    with open(out, "wb") as fh:
        pickle.dump({"type": tstr, "basis": list(W.piv.values()), "stats": stats, "primes": primes}, fh)


def cmd_test(tstr, files, n2=1500, n3=400):
    tbits = tuple(int(c) for c in tstr)
    W = Span()
    stats = {}
    allp = []
    for f in files:
        d = pickle.load(open(f, "rb"))
        assert d["type"] == tstr
        for row in d["basis"]:
            W.add(row)
        for k, v in d["stats"].items():
            stats[k] = stats.get(k, 0) + v
        allp += d["primes"]
    c1 = {}
    for (kind, *rest), v in stats.items():
        if kind == "c1":
            c1[rest[0]] = c1.get(rest[0], 0) + v
    c2 = sum(1 for k in stats if k[0] == "c2")
    print(f"type {tstr}: {len(allp)} primes (max {max(allp)}), rank W = {W.rank()}")
    print(f"   codim-1 boards per form: {[c1.get(k, 0) for k in range(len(FORMS))]}; codim-2 pairs hit: {c2}")
    rng = random.Random(99)
    A2, A3, Ainf = {}, {}, {}
    for roots, rho, tb, info, prec in H.dyadic_boards(n2, rng):
        if tb != tbits:
            continue
        for _ in range(4):
            rho2 = [(x if rng.random() < 0.5 else -x) for x in rho]
            row = H.dyadic_row(H.gen_values(roots, rho2), prec)
            if row is not None:
                A2.setdefault(W.nf(row), info)
    for roots, rho, info, prec in H.triadic_boards(n3, rng, tbits):
        for _ in range(4):
            rho2 = [(x if rng.random() < 0.5 else -x) for x in rho]
            row = H.odd_row(H.gen_values(roots, rho2), 3, prec)
            if row is not None:
                A3.setdefault(W.nf(row), info)
    got = 0
    while got < 3000:
        u = rng.uniform(-1, 1); v = rng.uniform(-1, 1)
        if abs(u) + abs(v) >= 1 or min(abs(u), abs(v), abs(abs(u) - abs(v))) < 1e-3:
            continue
        got += 1
        roots = {(i, j): math.sqrt(1 + i * u + j * v) for (i, j) in CELLS}
        NEG = 0
        for k, x in enumerate(H.gen_values(roots, [1.0] * 8)):
            if x < 0:
                NEG |= 1 << k
        Ainf.setdefault(W.nf(row_real(NGEN, NEG, UPPER)), (round(u, 3), round(v, 3)))
    hits = sum(1 for t3 in A3 for ti in Ainf if (t3 ^ ti) in A2)
    verdict = "COMPATIBLE" if hits else "OBSTRUCTED"
    print(f"RESULT type {tstr} rank={W.rank()} |A2|={len(A2)} |A3|={len(A3)} |Ainf|={len(Ainf)} "
          f"zero-sum pairs={hits}/{len(A3)*len(Ainf)} {verdict}", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "sample":
        cmd_sample(sys.argv[2], sys.argv[3], [int(x) for x in sys.argv[4:]])
    else:
        cmd_test(sys.argv[2], sys.argv[3:])
