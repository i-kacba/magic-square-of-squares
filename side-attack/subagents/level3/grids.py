"""chi_12 sign system on the 3x3 grid, tested on controls and on a search.

Cells are (i, j) in {-1,0,1}^2 with entry m + i*a + j*b.  Lemma (proved in
notes): every primitive progression x^2 + y^2 = 2 w^2 has xyw = +-1 mod 12,
i.e. chi12(x)chi12(y)chi12(w) = 1.  For a non-primitive line with content g,
chi12(xyw) = chi12(g).
"""
import itertools
import math
from collections import defaultdict

CELLS = [(i, j) for j in (1, 0, -1) for i in (-1, 0, 1)]
NAME = {(1, 1): "A", (-1, 1): "B", (-1, -1): "C", (1, -1): "D", (0, 0): "E",
        (0, 1): "N", (0, -1): "S", (1, 0): "Ea", (-1, 0): "W"}


def prog_lines():
    out = []
    for d in ((1, 0), (0, 1), (1, 1), (1, -1)):            # central lines
        out.append(((-d[0], -d[1]), (0, 0), d))
    for j in (1, -1):                                       # rows
        out.append(((-1, j), (0, j), (1, j)))
    for i in (1, -1):                                       # columns
        out.append(((i, -1), (i, 0), (i, 1)))
    return out


def magic_lines():
    return [((1, 0), (0, -1), (-1, 1)), ((-1, 0), (0, 1), (1, -1)),
            ((1, 0), (0, 1), (-1, -1)), ((-1, 0), (0, -1), (1, 1))]


def chi12(n):
    r = n % 12
    return 1 if r in (1, 11) else (-1 if r in (5, 7) else 0)


def isqrt_exact(n):
    if n < 0:
        return None
    r = math.isqrt(n)
    return r if r * r == n else None


def f2_consequences(lines):
    """Row-reduce the incidence system over F2 and return every combination
    of lines whose cell sum is a single cell (single-cell consequences)."""
    idx = {c: k for k, c in enumerate(CELLS)}
    vecs = []
    for L in lines:
        v = 0
        for c in L:
            v ^= 1 << idx[c]
        vecs.append(v)
    found = {}
    for mask in range(1, 1 << len(lines)):
        s = 0
        for k in range(len(lines)):
            if mask >> k & 1:
                s ^= vecs[k]
        if s and s & (s - 1) == 0:
            c = CELLS[s.bit_length() - 1]
            if c not in found or bin(mask).count("1") < bin(found[c]).count("1"):
                found[c] = mask
    return found


def grid(m, a, b):
    return {(i, j): m + i * a + j * b for (i, j) in CELLS}


def analyse(label, m, a, b):
    g = grid(m, a, b)
    roots = {c: isqrt_exact(v) for c, v in g.items()}
    sq = [NAME[c] for c in CELLS if roots[c] is not None]
    print(f"\n[{label}] m={m} a={a} b={b}; squares at {sq}")
    full = [L for L in prog_lines() if all(roots[c] is not None for c in L)]
    for L in full:
        x, w, y = (roots[c] for c in L)
        gl = math.gcd(math.gcd(x, w), y)
        print(f"  progression {[NAME[c] for c in L]} roots {(x, w, y)} content {gl}"
              f" chi12(xyw)={chi12(x*w*y)} chi12(content)={chi12(gl)}")
    # every F2-combination of full lines with odd support on <= 2 cells
    idx = {c: k for k, c in enumerate(CELLS)}
    for mask in range(1, 1 << len(full)):
        cnt = defaultdict(int)
        lhs = 1
        for k, L in enumerate(full):
            if mask >> k & 1:
                for c in L:
                    cnt[c] += 1
                x, w, y = (roots[c] for c in L)
                lhs *= chi12(math.gcd(math.gcd(x, w), y))
        odd = [c for c, n in cnt.items() if n % 2]
        if 1 <= len(odd) <= 2:
            val = 1
            for c in odd:
                val *= chi12(roots[c])
            print(f"  consequence: prod chi12 over {[NAME[c] for c in odd]} = {val};"
                  f" predicted {lhs} -> {'ok' if val == lhs else 'VIOLATED'}")


# ---------- search: squares at A,B,C,D,N,S,E (three APs centred at e^2) -----

def spf_sieve(n):
    s = list(range(n + 1))
    for p in range(2, math.isqrt(n) + 1):
        if s[p] == p:
            for q in range(p * p, n + 1, p):
                if s[q] == q:
                    s[q] = p
    return s


_GP = {}


def gauss_prime(p):
    if p not in _GP:
        for u in range(1, math.isqrt(p) + 1):
            v = isqrt_exact(p - u * u)
            if v is not None:
                _GP[p] = (u, v)
                break
    return _GP[p]


def gmul(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])


def two_e2_reps(e, spf):
    """All (x, y), 0 < x < y, with x^2 + y^2 = 2 e^2."""
    fac = defaultdict(int)
    n = e
    while n > 1:
        fac[spf[n]] += 1
        n //= spf[n]
    base = [(1, 1)]          # 1 + i
    scal = 1
    choices = []
    for p, k in fac.items():
        if p % 4 == 3:
            scal *= p ** k
        elif p == 2:
            scal *= 2 ** k   # (1+i)^{2k} = (2i)^k up to unit
        else:
            u, v = gauss_prime(p)
            opts = []
            for t in range(2 * k + 1):
                z = (1, 0)
                for _ in range(t):
                    z = gmul(z, (u, v))
                for _ in range(2 * k - t):
                    z = gmul(z, (u, -v))
                opts.append(z)
            choices.append(opts)
    reps = set()
    for combo in itertools.product(*choices):
        z = base[0]
        for c in combo:
            z = gmul(z, c)
        x, y = abs(z[0]) * scal, abs(z[1]) * scal
        if x != y and x and y:
            reps.add((min(x, y), max(x, y)))
    return reps


def search(limit):
    spf = spf_sieve(limit)
    hits = []
    for e in range(5, limit + 1, 2):
        if e % 3 == 0:
            continue
        reps = two_e2_reps(e, spf)
        if len(reps) < 3:
            continue
        D = {}
        for x, y in reps:
            d = (y * y - x * x) // 2
            D[d] = (x, y)
            D[-d] = (y, x)
        keys = sorted(D)
        for d1 in keys:
            for d3 in keys:
                if d3 <= d1 or (d1 + d3) % 2:
                    continue
                d2 = (d1 + d3) // 2
                if d2 <= 0 or d2 not in D:
                    continue
                b, a = d2, (d3 - d1) // 2
                if a <= 0 or a == b:
                    continue
                hits.append((e, a, b))
    return hits


def main():
    lines = prog_lines()
    cons = f2_consequences(lines)
    print("Full square, single-cell F2 consequences of the 8 progression lines:")
    for c, mask in cons.items():
        print(f"  chi12({NAME[c]}) = product of chi12(content) over "
              f"{[[NAME[x] for x in lines[k]] for k in range(8) if mask >> k & 1]}")

    analyse("Bremner 7-square", 425 ** 2, 373 ** 2 - 425 ** 2, 565 ** 2 - 425 ** 2)

    hits = search(60000)
    print(f"\nSearch e<=60000 (e coprime to 6): grids with squares at A,B,C,D,N,S,E: "
          f"{len(hits)}")
    stats = defaultdict(int)
    for e, a, b in hits:
        g = grid(e * e, a, b)
        roots = {c: isqrt_exact(v) for c, v in g.items()}
        assert all(roots[c] is not None for c in CELLS if NAME[c] not in ("W", "Ea"))
        pred = 1
        for L in [lines[1], lines[2], lines[3], lines[4], lines[5]]:
            x, w, y = (roots[c] for c in L)
            pred *= chi12(math.gcd(math.gcd(x, w), y))
        stats[(e % 12, pred, chi12(e) == pred)] += 1
        if len(hits) <= 40 or stats[(e % 12, pred, chi12(e) == pred)] <= 3:
            contents = [math.gcd(math.gcd(*(roots[c] for c in L[:2])), roots[L[2]])
                        for L in [lines[1], lines[2], lines[3], lines[4], lines[5]]]
            print(f"  e={e} a={a} b={b} e mod 12={e % 12} line contents={contents}"
                  f" extra squares: W={roots[(-1,0)] is not None} Ea={roots[(1,0)] is not None}")
    print("  (e mod 12, predicted chi12(e), identity holds): count")
    for k, v in sorted(stats.items()):
        print("   ", k, v)


if __name__ == "__main__":
    main()
