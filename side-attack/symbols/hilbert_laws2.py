#!/usr/bin/env python3
"""Reciprocity test on the quasi-etale cover: boards with all eight progressions primitive.

For a progression L with roots (x, w, y) (w the middle) put g_L = 2w + x + y.
On a primitive progression with positive roots g_L = 4r^2 or 2s^2, i.e. g_L = 2^t * square
with a global type bit t_L.  For a fixed type vector t in {0,1}^8 we use

  local boards at p:  (m,a,b) primitive, nine entries squares, signs of the roots such that
                      g_L / 2^t_L is a square in Q_p for every L, no prime dividing a full line;
  generators:         -1, 2, 3, roots, sums and differences of roots, rho_L = sqrt(g_L / 2^t_L).

W_t = span of the Hilbert-symbol vectors over local boards at p >= 5;
A_2, A_3, A_inf = classes mod W_t of the vectors at 2, 3 and the real place.
A global board of type t with positive roots needs a zero-sum triple in A_2 x A_3 x A_inf.

Usage: hilbert_laws2.py scan            -> list type vectors occurring 2-adically
       hilbert_laws2.py run TYPEBITS [boards_per_prime] [seed]
"""
import sys, random, itertools, math
from hilbert_laws import (CELLS_ALL, LINES, Span, row_from_bilinear, row_dyadic, row_real,
                          val_unit, padic_sqrt, dyadic_sqrt, solve_two)

PROG = ([((i, -1), (i, 0), (i, 1)) for i in (-1, 0, 1)] +
        [((-1, j), (0, j), (1, j)) for j in (-1, 0, 1)] +
        [((-1, -1), (0, 0), (1, 1)), ((-1, 1), (0, 0), (1, -1))])
CELLS = CELLS_ALL
PAIRS = list(itertools.combinations(CELLS, 2))
NGEN = 3 + 9 + 2 * len(PAIRS) + 8
UPPER = [((1 << NGEN) - 1) ^ ((1 << (f + 1)) - 1) for f in range(NGEN)]


def gen_values(roots, rho):
    out = [-1, 2, 3]
    out += [roots[c] for c in CELLS]
    for c, d in PAIRS:
        out.append(roots[c] + roots[d])
        out.append(roots[c] - roots[d])
    out += rho
    return out


def is_square_odd(x, p, prec):
    """x (mod p^prec) is a nonzero square in Q_p? returns (ok, valuation, unit)"""
    vu = val_unit(x, p, prec)
    if vu is None:
        return None
    v, u = vu
    if v & 1:
        return False
    return (pow(u % p, (p - 1) // 2, p) == 1), v, u


def odd_boards(p, per_prime, rng, tbits, K=18, budget=4_000_000):
    """Yield (signed roots dict, rho list, precision) for local boards of type tbits at odd p."""
    P = p ** K
    qr = [False] * p
    for x in range(1, p):
        qr[x * x % p] = True
    two_is_sq = qr[2 % p]
    forms_cells = [("cell", (1, i, j)) for (i, j) in CELLS]
    all_forms = forms_cells + [("line", f) for f in LINES]
    produced = 0
    tries = 0
    inv2 = pow(2, -1, P)
    while produced < per_prime and tries < budget:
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
        vals = {}
        for (i, j) in CELLS:
            nn = (m + i * a + j * b) % P
            r = nn % p
            if r:
                if not qr[r]:
                    ok = False
                    break
                vals[(i, j)] = (0, nn)
            else:
                vu = val_unit(nn, p, K)
                if vu is None or vu[0] % 2 or not qr[vu[1] % p]:
                    ok = False
                    break
                vals[(i, j)] = vu
        if not ok:
            continue
        # primitive lines: no line with all three roots divisible by p
        if any(all(vals[c][0] > 0 for c in L) for L in PROG):
            continue
        roots = {}
        minprec = K
        for c, (v, u) in vals.items():
            s = padic_sqrt(u % p ** (K - v), p, K - v)
            roots[c] = p ** (v // 2) * s
            minprec = min(minprec, K - v + v // 2)
        prec = minprec - 1
        # enumerate sign patterns compatible with the type vector
        base = [roots[c] for c in CELLS]
        idx = {c: k for k, c in enumerate(CELLS)}
        found = []
        patterns = list(range(512))
        rng.shuffle(patterns)
        for pat in patterns:
            sr = [(-base[k] if (pat >> k) & 1 else base[k]) for k in range(9)]
            rho = []
            good = True
            for L, t in zip(PROG, tbits):
                g = 2 * sr[idx[L[1]]] + sr[idx[L[0]]] + sr[idx[L[2]]]
                if t:
                    g = g * inv2
                res = is_square_odd(g, p, prec)
                if res is None or res is False or not res[0]:
                    good = False
                    break
                _, v, u = res
                kk = prec - v
                if kk < 4:
                    good = False
                    break
                rho.append(p ** (v // 2) * padic_sqrt(u % p ** kk, p, kk))
            if good:
                found.append((sr, rho))
                if len(found) >= 6:
                    break
        if not found:
            continue
        produced += 1
        for sr, rho in found:
            for _ in range(3):
                rho2 = [(x if rng.random() < 0.5 else -x) for x in rho]
                yield {c: sr[idx[c]] for c in CELLS}, rho2, prec - 4


def odd_row(vals, p, prec):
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
    return row_from_bilinear(NGEN, A, X, p % 4 == 3, UPPER)


def dyadic_row(vals, prec):
    A = E = O = 0
    for k, x in enumerate(vals):
        y = x % (1 << prec)
        if y == 0:
            return None
        v = (y & -y).bit_length() - 1
        if v > prec - 8:
            return None
        u = (y >> v) % 8
        if v & 1:
            A |= 1 << k
        if u in (3, 7):
            E |= 1 << k
        if u in (3, 5):
            O |= 1 << k
    return row_dyadic(NGEN, A, E, O, UPPER)


def dyadic_boards(count, rng, K=140):
    """Yield (roots dict, rho, tbits, info) over 2-adic boards and all valid sign patterns."""
    P = 1 << K
    idx = {c: k for k, c in enumerate(CELLS)}
    for _ in range(count):
        al, be = rng.randrange(3, 9), rng.randrange(3, 9)
        a = ((rng.randrange(P) | 1) << al) % P
        b = ((rng.randrange(P) | 1) << be) % P
        m = (1 + 8 * rng.randrange(P)) % P
        base = [dyadic_sqrt((m + i * a + j * b) % P, K - 2) for (i, j) in CELLS]
        prec = K - 4
        for pat in range(512):
            sr = [(-base[k] if (pat >> k) & 1 else base[k]) for k in range(9)]
            tb = []
            rho = []
            good = True
            for L in PROG:
                g = (2 * sr[idx[L[1]]] + sr[idx[L[0]]] + sr[idx[L[2]]]) % (1 << prec)
                if g == 0:
                    good = False
                    break
                v = (g & -g).bit_length() - 1
                # g = 2 s^2 (v = 1) or g = 4 r^2 (v even >= 2); r may be even
                if v != 1 and (v & 1 or v > prec - 40):
                    good = False
                    break
                u = g >> v
                if u % 8 != 1:
                    good = False
                    break
                tb.append(1 if v == 1 else 0)
                r = dyadic_sqrt(u % (1 << (prec - v)), prec - v - 3)
                rho.append(r if v == 1 else (r << (v // 2)))
            if good:
                yield {c: sr[idx[c]] for c in CELLS}, rho, tuple(tb), (al, be, pat), prec - 12


def triadic_boards(count, rng, tbits, K=40):
    P = 3 ** K
    idx = {c: k for k, c in enumerate(CELLS)}
    inv2 = pow(2, -1, P)
    for _ in range(count):
        al, be = rng.choice([1, 1, 2, 3, 4]), rng.choice([1, 1, 2, 3, 4])
        a = 3 ** al * rng.randrange(1, P) % P
        b = 3 ** be * rng.randrange(1, P) % P
        m = (1 + 3 * rng.randrange(P)) % P
        base = [padic_sqrt((m + i * a + j * b) % P, 3, K) for (i, j) in CELLS]
        for pat in range(512):
            sr = [(-base[k] if (pat >> k) & 1 else base[k]) for k in range(9)]
            rho = []
            good = True
            for L, t in zip(PROG, tbits):
                g = 2 * sr[idx[L[1]]] + sr[idx[L[0]]] + sr[idx[L[2]]]
                if t:
                    g = g * inv2
                res = is_square_odd(g, 3, K - 2)
                if res is None or res is False or not res[0]:
                    good = False
                    break
                _, v, u = res
                kk = K - 2 - v
                if kk < 6:
                    good = False
                    break
                rho.append(3 ** (v // 2) * padic_sqrt(u % 3 ** kk, 3, kk))
            if good:
                yield {c: sr[idx[c]] for c in CELLS}, rho, (al, be, pat), K - 10


def scan():
    rng = random.Random(7)
    seen = {}
    for roots, rho, tb, info, prec in dyadic_boards(400, rng):
        seen[tb] = seen.get(tb, 0) + 1
    print(f"{len(seen)} type vectors occur 2-adically (rows i=-1,0,1; cols j=-1,0,1; diag, antidiag)")
    for tb, cnt in sorted(seen.items()):
        print("".join(map(str, tb)), cnt)


def run(tstr, per_prime, seed):
    tbits = tuple(int(ch) for ch in tstr)
    rng = random.Random(seed)
    W = Span()
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
              101, 103, 107, 109, 113, 127, 137, 193]
    for p in primes:
        before = W.rank()
        nb = 0
        for roots, rho, prec in odd_boards(p, per_prime, rng, tbits):
            nb += 1
            row = odd_row(gen_values(roots, rho), p, prec)
            if row:
                W.add(row)
        print(f"type {tstr} p={p} rows={nb} rank {before} -> {W.rank()}", flush=True)
    A2, A3, Ainf = {}, {}, {}
    for roots, rho, tb, info, prec in dyadic_boards(2 * per_prime, rng):
        if tb != tbits:
            continue
        for _ in range(4):
            rho2 = [(x if rng.random() < 0.5 else -x) for x in rho]
            row = dyadic_row(gen_values(roots, rho2), prec)
            if row is not None:
                A2.setdefault(W.nf(row), info)
    for roots, rho, info, prec in triadic_boards(per_prime, rng, tbits):
        for _ in range(4):
            rho2 = [(x if rng.random() < 0.5 else -x) for x in rho]
            row = odd_row(gen_values(roots, rho2), 3, prec)
            if row is not None:
                A3.setdefault(W.nf(row), info)
    got = 0
    while got < 3000:
        u = rng.uniform(-1, 1); v = rng.uniform(-1, 1)
        if abs(u) + abs(v) >= 1 or min(abs(u), abs(v), abs(abs(u) - abs(v))) < 1e-3:
            continue
        got += 1
        roots = {(i, j): math.sqrt(1 + i * u + j * v) for (i, j) in CELLS}
        rho = [1.0] * 8
        NEG = 0
        for k, x in enumerate(gen_values(roots, rho)):
            if x < 0:
                NEG |= 1 << k
        Ainf.setdefault(W.nf(row_real(NGEN, NEG, UPPER)), (round(u, 3), round(v, 3)))
    hits = sum(1 for t3 in A3 for ti in Ainf if (t3 ^ ti) in A2)
    verdict = "COMPATIBLE" if hits else ("OBSTRUCTED" if A2 and A3 else "EMPTY-LOCAL")
    print(f"RESULT type {tstr} rank={W.rank()} |A2|={len(A2)} |A3|={len(A3)} |Ainf|={len(Ainf)} "
          f"zero-sum pairs={hits}/{len(A3)*len(Ainf)} {verdict}", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "scan":
        scan()
    else:
        run(sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 150,
            int(sys.argv[4]) if len(sys.argv) > 4 else 1)
