#!/usr/bin/env python3
"""Brauer-Manin style test with Hilbert symbols of root sums and differences.

Board: nine entries m + i*a + j*b, (i,j) in {-1,0,1}^2, all squares; roots r[c].
Generators (integers attached to a board with a choice of signs of the roots):
    -1, 2, 3, the roots r[c], and r[c] + r[d], r[c] - r[d] for pairs c < d.
For every place p the vector h_p = ((f,g)_p)_{f<g} in F_2^N is computed.

W   = F_2-span of the vectors h_p over all local boards at all primes p >= 5.
A_v = { h_v mod W } for v = 2, 3 and the real place (real place: positive roots).

Hilbert reciprocity: a global board with positive roots gives
    h_2 + h_3 + h_inf = sum over p >= 5 of h_p  in W.
So if 0 is not in A_2 + A_3 + A_inf there is no global board.

Usage: hilbert_laws.py [cells] [samples_per_prime] [seed]
  cells: 9-character 0/1 mask in row-major order of (i,j), i = -1,0,1 outer, j inner
         (default all ones). Only the selected entries are required to be squares.
"""
import sys, random, itertools, math

CELLS_ALL = [(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1)]
LINES = [(0, 1, 0), (0, 0, 1), (0, 1, 1), (0, 1, -1),
         (0, 2, 1), (0, 2, -1), (0, 1, 2), (0, 1, -2)]


def make_generators(cells):
    """Names of generators; index layout used everywhere."""
    gens = [("const", -1), ("const", 2), ("const", 3)]
    for c in cells:
        gens.append(("root", c))
    for c, d in itertools.combinations(cells, 2):
        gens.append(("sum", c, d))
        gens.append(("diff", c, d))
    return gens


def gen_values(gens, roots):
    """Integer (or modular) values of all generators for a dict of roots."""
    out = []
    for g in gens:
        if g[0] == "const":
            out.append(g[1])
        elif g[0] == "root":
            out.append(roots[g[1]])
        elif g[0] == "sum":
            out.append(roots[g[1]] + roots[g[2]])
        else:
            out.append(roots[g[1]] - roots[g[2]])
    return out


# ---------------------------------------------------------------- rows
def row_from_bilinear(n, A, X, s, upper_masks):
    """Row with entries alpha_f*chi_g + alpha_g*chi_f + s*alpha_f*alpha_g, f<g.
    A, X: bit masks of alpha and chi over generators."""
    row = 0
    for f in range(n):
        r = 0
        if (A >> f) & 1:
            r ^= X
            if s:
                r ^= A
        if (X >> f) & 1:
            r ^= A
        row |= (r & upper_masks[f]) << (f * n)
    return row


def row_dyadic(n, A, E, O, upper_masks):
    """(f,g)_2 = eps_f eps_g + alpha_f omega_g + alpha_g omega_f."""
    row = 0
    for f in range(n):
        r = 0
        if (E >> f) & 1:
            r ^= E
        if (A >> f) & 1:
            r ^= O
        if (O >> f) & 1:
            r ^= A
        row |= (r & upper_masks[f]) << (f * n)
    return row


def row_real(n, NEG, upper_masks):
    row = 0
    for f in range(n):
        if (NEG >> f) & 1:
            row |= (NEG & upper_masks[f]) << (f * n)
    return row


# ---------------------------------------------------------------- linear algebra
class Span:
    def __init__(self):
        self.piv = {}

    def reduce(self, v):
        piv = self.piv
        while v:
            h = v.bit_length() - 1
            b = piv.get(h)
            if b is None:
                return v
            v ^= b
        return 0

    def nf(self, v):
        """Normal form modulo the span: no pivot bit set."""
        piv = self.piv
        out = 0
        while v:
            h = v.bit_length() - 1
            b = piv.get(h)
            if b is None:
                out |= 1 << h
                v ^= 1 << h
            else:
                v ^= b
        return out

    def add(self, v):
        v = self.reduce(v)
        if v:
            self.piv[v.bit_length() - 1] = v
            return True
        return False

    def rank(self):
        return len(self.piv)


# ---------------------------------------------------------------- p-adic tools
def val_unit(x, p, mod_exp):
    """valuation and unit part of x modulo p^mod_exp; None if x == 0 mod p^(mod_exp-2)."""
    x %= p ** mod_exp
    if x == 0:
        return None
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    if v > mod_exp - 3:
        return None
    return v, x


def sqrt_mod_p(n, p):
    n %= p
    for x in range(p):
        if (x * x - n) % p == 0:
            return x
    return None


def padic_sqrt(n, p, k):
    """sqrt of a unit n modulo p^k (odd p), or None."""
    x = sqrt_mod_p(n, p)
    if x is None or x == 0:
        return None
    mod = p
    for _ in range(k.bit_length() + 1):
        mod = min(mod * mod, p ** k)
        x = (x + n * pow(x, -1, mod)) * pow(2, -1, mod) % mod
        if mod == p ** k:
            # one more step for safety
            x = (x + n * pow(x, -1, mod)) * pow(2, -1, mod) % mod
            break
    assert (x * x - n) % p ** k == 0
    return x


def dyadic_sqrt(n, k):
    """sqrt of n = 1 mod 8 modulo 2^k."""
    assert n % 8 == 1
    x = 1
    for e in range(3, k + 1):
        if (x * x - n) % (1 << (e + 1)):
            x += 1 << (e - 1)
    # x*x = n mod 2^(k+1)
    return x % (1 << k)


def solve_two(forms, targets, p, K, rng):
    """Random (m,a,b) mod p^K with form_k(m,a,b) = targets[k] (len 1 or 2)."""
    P = p ** K
    for _ in range(50):
        vec = [rng.randrange(P) for _ in range(3)]
        if len(forms) == 1:
            f = forms[0]
            idx = [t for t in range(3) if f[t] % p]
            if not idx:
                return None
            t = rng.choice(idx)
            rest = sum(f[s] * vec[s] for s in range(3) if s != t)
            vec[t] = (targets[0] - rest) * pow(f[t], -1, P) % P
            return vec
        f, g = forms
        pairs = [(s, t) for s in range(3) for t in range(s + 1, 3)
                 if (f[s] * g[t] - f[t] * g[s]) % p]
        if not pairs:
            return None
        s, t = rng.choice(pairs)
        r = 3 - s - t
        det = (f[s] * g[t] - f[t] * g[s]) % P
        inv = pow(det, -1, P)
        c1 = (targets[0] - f[r] * vec[r]) % P
        c2 = (targets[1] - g[r] * vec[r]) % P
        vec[s] = (c1 * g[t] - c2 * f[t]) * inv % P
        vec[t] = (f[s] * c2 - g[s] * c1) * inv % P
        return vec
    return None


def local_boards_odd(p, cells, count, rng, K=16):
    """Yield dicts of p-adic roots (mod p^Kr) of local boards at odd p >= 3."""
    P = p ** K
    qr = [False] * p
    for x in range(1, p):
        qr[x * x % p] = True
    forms_cells = [(1, i, j) for (i, j) in cells]
    all_forms = [("cell", f) for f in forms_cells] + [("line", f) for f in LINES]
    produced = 0
    tries = 0
    while produced < count and tries < count * 200000:
        tries += 1
        nspecial = rng.choice([0, 1, 1, 1, 2, 2, 2, 2])
        chosen = rng.sample(all_forms, nspecial)
        forms, targets = [], []
        for kind, f in chosen:
            v = rng.choice([2, 2, 4]) if kind == "cell" else rng.choice([1, 1, 2, 2, 3, 4])
            unit = rng.randrange(1, P)
            while unit % p == 0:
                unit = rng.randrange(1, P)
            forms.append(f)
            targets.append(p ** v * unit % P)
        if nspecial == 0:
            vec = [rng.randrange(P) for _ in range(3)]
        else:
            vec = solve_two(forms, targets, p, K, rng)
            if vec is None:
                continue
        m, a, b = vec
        if p == 3:
            # boards localised at 3: all entries are units, so 3 | a, b
            pass
        if m % p == 0 and a % p == 0 and b % p == 0:
            continue
        roots = {}
        ok = True
        minprec = K
        for (i, j) in cells:
            n = (m + i * a + j * b) % P
            vu = val_unit(n, p, K)
            if vu is None:
                ok = False
                break
            v, u = vu
            if v % 2 or not qr[u % p]:
                ok = False
                break
            t = v // 2
            s = padic_sqrt(u % p ** (K - v), p, K - v)
            roots[(i, j)] = p ** t * s
            minprec = min(minprec, K - v + t)
        if not ok:
            continue
        produced += 1
        yield roots, minprec, (m, a, b)


def odd_row(gens, vals, p, prec, n, upper_masks):
    A = X = 0
    for idx, x in enumerate(vals):
        vu = val_unit(x, p, prec)
        if vu is None:
            return None
        v, u = vu
        if v & 1:
            A |= 1 << idx
        if pow(u % p, (p - 1) // 2, p) != 1:
            X |= 1 << idx
    return row_from_bilinear(n, A, X, p % 4 == 3, upper_masks)


def dyadic_row(gens, vals, prec, n, upper_masks):
    A = E = O = 0
    for idx, x in enumerate(vals):
        y = x % (1 << prec)
        if y == 0:
            return None
        v = (y & -y).bit_length() - 1
        if v > prec - 6:
            return None
        u = (y >> v) % 8
        if v & 1:
            A |= 1 << idx
        if u in (3, 7):
            E |= 1 << idx
        if u in (3, 5):
            O |= 1 << idx
    return row_dyadic(n, A, E, O, upper_masks)


def main():
    mask = sys.argv[1] if len(sys.argv) > 1 else "111111111"
    per_prime = int(sys.argv[2]) if len(sys.argv) > 2 else 300
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    rng = random.Random(seed)
    cells = [c for c, bit in zip(CELLS_ALL, mask) if bit == "1"]
    gens = make_generators(cells)
    n = len(gens)
    upper_masks = [((1 << n) - 1) ^ ((1 << (f + 1)) - 1) for f in range(n)]
    print(f"cells={mask} generators={n} symbols={n*(n-1)//2}", flush=True)

    W = Span()
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
    signs_per_board = 12
    for p in primes:
        before = W.rank()
        nb = 0
        for roots, prec, _ in local_boards_odd(p, cells, per_prime, rng):
            nb += 1
            for _ in range(signs_per_board):
                sr = {c: (r if rng.random() < 0.5 else -r) for c, r in roots.items()}
                vals = gen_values(gens, sr)
                row = odd_row(gens, vals, p, prec, n, upper_masks)
                if row:
                    W.add(row)
        print(f"p={p} boards={nb} rank {before} -> {W.rank()}", flush=True)

    # ------------- places 2, 3, infinity
    def collect(kind, count):
        seen = {}
        if kind == 3:
            got = 0
            P = 3 ** 30
            while got < count:
                al, be = rng.choice([1, 1, 2, 3, 4]), rng.choice([1, 1, 2, 3, 4])
                a = 3 ** al * rng.randrange(1, P)
                b = 3 ** be * rng.randrange(1, P)
                m = 1 + 3 * rng.randrange(P)
                a %= P; b %= P
                roots = {}
                bad = False
                for (i, j) in cells:
                    nn = (m + i * a + j * b) % P
                    if nn % 3 != 1:
                        bad = True; break
                    roots[(i, j)] = padic_sqrt(nn, 3, 30)
                if bad:
                    continue
                got += 1
                for _ in range(signs_per_board * 2):
                    sr = {c: (r if rng.random() < 0.5 else -r) for c, r in roots.items()}
                    row = odd_row(gens, gen_values(gens, sr), 3, 30, n, upper_masks)
                    if row is None:
                        continue
                    seen.setdefault(W.nf(row), (m, a, b, al, be))
        elif kind == 2:
            got = 0
            K = 120
            P = 1 << K
            while got < count:
                al, be = rng.randrange(3, 10), rng.randrange(3, 10)
                a = (rng.randrange(P) | 1) << al
                b = (rng.randrange(P) | 1) << be
                m = 1 + 8 * rng.randrange(P)
                a %= P; b %= P
                roots = {}
                for (i, j) in cells:
                    nn = (m + i * a + j * b) % P
                    roots[(i, j)] = dyadic_sqrt(nn, K - 2)
                got += 1
                for _ in range(signs_per_board * 2):
                    sr = {c: (r if rng.random() < 0.5 else -r) for c, r in roots.items()}
                    row = dyadic_row(gens, gen_values(gens, sr), K - 4, n, upper_masks)
                    if row is None:
                        continue
                    seen.setdefault(W.nf(row), (al, be))
        else:
            got = 0
            while got < count:
                u = rng.uniform(-1, 1); v = rng.uniform(-1, 1)
                if abs(u) + abs(v) >= 1 or min(abs(u), abs(v), abs(abs(u) - abs(v))) < 1e-3:
                    continue
                roots = {(i, j): math.sqrt(1 + i * u + j * v) for (i, j) in cells}
                got += 1
                NEG = 0
                for idx, x in enumerate(gen_values(gens, roots)):
                    if x < 0:
                        NEG |= 1 << idx
                seen.setdefault(W.nf(row_real(n, NEG, upper_masks)), (round(u, 3), round(v, 3)))
        return seen

    A2 = collect(2, 1500)
    A3 = collect(3, 800)
    Ainf = collect(0, 3000)
    print(f"rank W = {W.rank()}  |A2|={len(A2)} |A3|={len(A3)} |Ainf|={len(Ainf)}", flush=True)
    hits = 0
    examples = []
    for t3 in A3:
        for ti in Ainf:
            if (t3 ^ ti) in A2:
                hits += 1
                if len(examples) < 5:
                    examples.append((A2[t3 ^ ti], A3[t3][3:], Ainf[ti]))
    print(f"zero-sum triples (compatible local shapes): {hits} of {len(A3)*len(Ainf)} (3,inf) pairs")
    for ex in examples:
        print("  example (2-adic valuations, 3-adic valuations, real (u,v)):", ex)
    if hits == 0:
        print("NO compatible triple: candidate reciprocity obstruction (verify sampling!)")


if __name__ == "__main__":
    main()
