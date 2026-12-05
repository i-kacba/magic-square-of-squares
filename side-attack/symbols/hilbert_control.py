#!/usr/bin/env python3
"""Positive control for hilbert_laws2.py on global partial boards.

For a rational partial board (cells C squares, lines inside C) with positive roots we take the
actual classes d_L = squarefree part of g_L = 2w + x + y, build W from *local* partial boards
with the same classes, and check
  (1) the global Hilbert product formula for the actual example (tests the symbol code);
  (2) the symbol vector of the actual example at every p >= 5 lies in W (tests the sampling).
"""
import sys, random, itertools, math
from hilbert_laws import (CELLS_ALL, LINES, Span, row_from_bilinear, row_dyadic, row_real,
                          val_unit, padic_sqrt, solve_two)
from hilbert_laws2 import PROG

def squarefree_part(n):
    s = 1
    d = 2
    n0 = abs(n)
    while d * d <= n0:
        c = 0
        while n0 % d == 0:
            n0 //= d
            c += 1
        if c & 1:
            s *= d
        d += 1
    return s * n0 * (1 if n > 0 else -1)

def prime_factors(n):
    n = abs(n)
    out = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            out.add(d)
            n //= d
        d += 1
    if n > 1:
        out.add(n)
    return out

class Setup:
    def __init__(self, cells, lines, dcls):
        self.cells = cells
        self.lines = lines
        self.dcls = dcls
        self.pairs = list(itertools.combinations(cells, 2))
        self.n = 3 + len(cells) + 2 * len(self.pairs) + len(lines)
        self.upper = [((1 << self.n) - 1) ^ ((1 << (f + 1)) - 1) for f in range(self.n)]

    def gens(self, roots, rho):
        out = [-1, 2, 3] + [roots[c] for c in self.cells]
        for c, d in self.pairs:
            out.append(roots[c] + roots[d])
            out.append(roots[c] - roots[d])
        return out + list(rho)

    def odd_row(self, vals, p, prec):
        A = X = 0
        for k, x in enumerate(vals):
            vu = val_unit(x, p, prec)
            if vu is None:
                return None
            v, u = vu
            if v & 1:
                A |= 1 << k
            if pow(u % p, (p - 1) // 2, p) != 1:
                X |= 1 << k
        return row_from_bilinear(self.n, A, X, p % 4 == 3, self.upper)

    def dyadic_row_int(self, vals):
        A = E = O = 0
        for k, x in enumerate(vals):
            v = (x & -x).bit_length() - 1
            u = (x >> v) % 8
            if v & 1:
                A |= 1 << k
            if u in (3, 7):
                E |= 1 << k
            if u in (3, 5):
                O |= 1 << k
        return row_dyadic(self.n, A, E, O, self.upper)

    def real_row(self, vals):
        NEG = 0
        for k, x in enumerate(vals):
            if x < 0:
                NEG |= 1 << k
        return row_real(self.n, NEG, self.upper)

    def local_rows(self, p, count, rng, K=18, budget=3_000_000):
        P = p ** K
        qr = [False] * p
        for x in range(1, p):
            qr[x * x % p] = True
        all_forms = [("cell", (1, i, j)) for (i, j) in self.cells] + [("line", f) for f in LINES]
        idx = {c: k for k, c in enumerate(self.cells)}
        nc = len(self.cells)
        dinv = [pow(d, -1, P) if d % p else None for d in self.dcls]
        produced = tries = 0
        while produced < count and tries < budget:
            tries += 1
            nspecial = rng.choice([1, 1, 2, 2, 2])
            chosen = rng.sample(all_forms, nspecial)
            forms, targets = [], []
            for kind, f in chosen:
                v = rng.choice([2, 2, 4]) if kind == "cell" else rng.choice([1, 1, 2, 2, 3, 4])
                unit = rng.randrange(1, P)
                while unit % p == 0:
                    unit = rng.randrange(1, P)
                forms.append(f)
                targets.append(p ** v * unit % P)
            vec = solve_two(forms, targets, p, K, rng)
            if vec is None:
                continue
            m, a, b = vec
            if m % p == 0 and a % p == 0 and b % p == 0:
                continue
            ok = True
            base = []
            minprec = K
            for (i, j) in self.cells:
                nn = (m + i * a + j * b) % P
                vu = val_unit(nn, p, K)
                if vu is None or vu[0] % 2 or not qr[vu[1] % p]:
                    ok = False
                    break
                v, u = vu
                base.append(p ** (v // 2) * padic_sqrt(u % p ** (K - v), p, K - v))
                minprec = min(minprec, K - v + v // 2)
            if not ok:
                continue
            prec = minprec - 1
            pats = list(range(1 << nc))
            rng.shuffle(pats)
            found = 0
            for pat in pats[:256]:
                sr = [(-base[k] if (pat >> k) & 1 else base[k]) for k in range(nc)]
                rho = []
                good = True
                for L, d in zip(self.lines, self.dcls):
                    g = 2 * sr[idx[L[1]]] + sr[idx[L[0]]] + sr[idx[L[2]]]
                    # g / d must be a square in Q_p; d may be divisible by p (to the first power)
                    vu = val_unit(g, p, prec)
                    if vu is None:
                        good = False
                        break
                    v, u = vu
                    dv = 1 if d % p == 0 else 0
                    du = (d // p if dv else d) % p
                    if (v - dv) % 2 or v < dv:
                        good = False
                        break
                    q = u * pow(du, -1, p) % p
                    if pow(q, (p - 1) // 2, p) != 1:
                        good = False
                        break
                    kk = prec - v
                    if kk < 4:
                        good = False
                        break
                    dunit = (d // p if dv else d)
                    rho.append(p ** ((v - dv) // 2) *
                               padic_sqrt(u * pow(dunit, -1, p ** kk) % p ** kk, p, kk))
                if good:
                    found += 1
                    for _ in range(2):
                        rho2 = [(x if rng.random() < 0.5 else -x) for x in rho]
                        yield self.odd_row(self.gens({c: sr[idx[c]] for c in self.cells}, rho2),
                                           p, prec - 4)
                    if found >= 6:
                        break
            if found:
                produced += 1


def control(name, m, a, b, cells, per_prime=200, seed=3):
    rng = random.Random(seed)
    roots = {}
    for (i, j) in cells:
        n = m + i * a + j * b
        r = math.isqrt(n)
        assert r * r == n, (name, i, j, n)
        roots[(i, j)] = r
    lines = [L for L in PROG if all(c in roots for c in L)]
    dcls, rho = [], []
    for L in lines:
        g = 2 * roots[L[1]] + roots[L[0]] + roots[L[2]]
        d = squarefree_part(g)
        r = math.isqrt(g // d)
        assert r * r * d == g
        dcls.append(d)
        rho.append(r)
    S = Setup(cells, lines, dcls)
    vals = S.gens(roots, rho)
    assert all(v != 0 for v in vals)
    primes = set()
    for v in vals:
        primes |= prime_factors(v)
    total = S.real_row(vals) ^ S.dyadic_row_int(vals)
    big = sorted(p for p in primes if p >= 5)
    rows = {}
    for p in sorted(primes - {2}):
        row = S.odd_row(vals, p, 60)
        total ^= row
        rows[p] = row
    print(f"{name}: cells={len(cells)} lines={len(lines)} classes={dcls} gens={S.n} "
          f"product formula {'OK' if total == 0 else 'FAILS'}")
    # W from local sampling.  Primes of the example are sampled too (same residue behaviour is
    # not assumed), together with a spread of small primes.
    W = Span()
    sample_primes = sorted(set([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67,
                                71, 73, 79, 83, 89, 97]) | {p for p in big if p < 2000})
    for p in sample_primes:
        for row in S.local_rows(p, per_prime, rng):
            if row:
                W.add(row)
    bad = [p for p in big if rows[p] and W.reduce(rows[p])]
    nz = [p for p in big if rows[p]]
    print(f"   rank W={W.rank()}  primes>=5 with nonzero vector: {nz}")
    print(f"   vectors outside W at: {bad}  ->  {'SAMPLING INCOMPLETE' if bad else 'all inside W'}")
    glob = rows.get(3, 0) ^ S.real_row(vals) ^ S.dyadic_row_int(vals)
    print(f"   h_2+h_3+h_inf in W: {W.reduce(glob) == 0}")


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    cross = [(0, 0), (-1, 0), (1, 0), (0, -1), (0, 1)]
    if which in ("all", "cross"):
        control("cross e=65", 65 * 65, 2016, 3696, cross)
    if which in ("all", "bremner"):
        bcells = [(0, 0), (1, 0), (0, 1), (-1, -1), (1, -1), (0, -1), (1, 1)]
        control("Bremner seven", 425 * 425, -41496, 138600, bcells)
