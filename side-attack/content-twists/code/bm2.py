"""General Brauer-Manin test with the 28 Note-9 classes on a content twist {L: d_L}.

Local symbol sets: inf (real points of the positive twist), 2 and 3 (integer box + random points
near the trivial square), every content prime (points near the node of its line, transverse
coordinate random).  Other primes q >= 5 contribute 0 (Note 9; spot-checked by `checkq`).
Reports whether a zero-sum combination exists.
"""
import sys, itertools, math, random
from fractions import Fraction
from core import *
from localdata import legendre
from census import eps_forced
import bm
from bm import (symvec, classfields, fields_of_class, hensel_sqrt, local_vectors, near_trivial,
                box, real_vectors)

rng = random.Random(5)


def solve3(rows, rhs):
    """solve 3x3 rational system rows*(m,a,b) = rhs"""
    A = [[Fraction(x) for x in r] + [Fraction(y)] for r, y in zip(rows, rhs)]
    for i in range(3):
        piv = next(k for k in range(i, 3) if A[k][i] != 0)
        A[i], A[piv] = A[piv], A[i]
        for k in range(3):
            if k != i and A[k][i] != 0:
                f = A[k][i] / A[i][i]
                A[k] = [x - f * y for x, y in zip(A[k], A[i])]
    return [A[i][3] / A[i][i] for i in range(3)]


def node_symbols(p0, L, want, npts=80, K=None):
    if K is None:
        K = 6 if p0 > 1000 else 16
    M = p0 ** K
    prec = K - 2
    x, w, y = LINES[L]
    other = [c for c in CELLS if c not in LINES[L]]
    out = set()
    got = tries = 0
    while got < npts and tries < 50 * npts:
        tries += 1
        s, t = rng.randint(-60, 60), rng.randint(-60, 60)
        if math.gcd(s, t) != 1 or (s + t) % 2 == 0:
            continue
        X, W, Y = s * s - t * t - 2 * s * t, s * s + t * t, s * s - t * t + 2 * s * t
        if X * W * Y % p0 == 0:
            continue
        cs = rng.choice(other)
        kappa = rng.randint(1, 10 ** 6)
        tau = rng.randint(1, 10 ** 6)          # transverse scale: g_L = p0*tau*(2W+X+Y) takes every class
        if tau % p0 == 0:
            continue
        sol = solve3([(1, x[0], x[1]), (1, w[0], w[1]), (1, cs[0], cs[1])],
                     [p0 * p0 * tau * tau * X * X, p0 * p0 * tau * tau * W * W, kappa])
        mab = [int(f.numerator * pow(f.denominator, -1, M) % M) for f in sol]
        base = {}
        ok = True
        for c in CELLS:
            r = hensel_sqrt(value(*mab, c) % M, p0, K)
            if r is None:
                ok = False; break
            base[c] = r
        if not ok:
            continue
        got += 1
        nz = [c for c in CELLS if c != (0, 0)]
        for signs in itertools.product((1, -1), repeat=8):
            roots = dict(base)
            for sg, c in zip(signs, nz):
                roots[c] = (sg * roots[c]) % M
            cf = classfields(roots, p0, M, prec)
            if cf is None or cf != want:
                continue
            sv = symvec(roots, p0, M, prec)
            if sv is not None:
                out.add(sv)
    return out, got


_cache = {}


def base_sets():
    if not _cache:
        _cache["inf"] = real_vectors(800)
        _cache["pts2"] = list(itertools.chain(near_trivial(2, 600, 120, 3, 14), box(20)))
        _cache["pts3"] = list(itertools.chain(near_trivial(3, 500, 60, 1, 7), box(10)))
    return _cache


def bm_test(contents, verbose=True):
    d = [1] * 8
    for L, x in contents.items():
        d[L] = x
    c = board_class_vector(d, eps_forced(d))
    bs = base_sets()
    Ainf = bs["inf"]
    A2, _ = local_vectors(2, bs["pts2"], 120, fields_of_class(c, 2))
    A3, _ = local_vectors(3, bs["pts3"], 60, fields_of_class(c, 3))
    sets = [("inf", Ainf), ("2", A2), ("3", A3)]
    for L, x in contents.items():
        n = x
        q = 5
        while n > 1:
            if n % q == 0:
                n //= q
                Ap, got = node_symbols(q, L, fields_of_class(c, q))
                sets.append((str(q), Ap))
            q += 2
    # zero-sum search by iterated sumsets
    acc = {0}
    for name, A in sets:
        acc = {u ^ v for u in acc for v in A}
    ok = 0 in acc
    if verbose:
        print(f"  contents {{{', '.join(LNAME[L] + ':' + str(x) for L, x in contents.items())}}}: "
              + " ".join(f"|A_{n}|={len(A)}" for n, A in sets) + f"  zero-sum: {ok}")
    return ok, sets


def checkq(q, npts=300, K=8):
    """symbol vectors at a small good prime q over sampled points of V(Q_q), all classes"""
    M = q ** K
    prec = K - 2
    nonzero = tot = 0
    pts = list(near_trivial(q, npts, K, 1, 3)) + list(box(6))
    for (m, a, b) in pts:
        base = {}
        ok = True
        for c in CELLS:
            r = hensel_sqrt(value(m, a, b, c) % M, q, K)
            if r is None:
                ok = False; break
            base[c] = r
        if not ok:
            continue
        nz = [c for c in CELLS if c != (0, 0)]
        base = next(bm.primitive_scalings(base, q, M))
        for signs in itertools.product((1, -1), repeat=8):
            roots = dict(base)
            for sg, cc in zip(signs, nz):
                roots[cc] = (sg * roots[cc]) % M
            sv = symvec(roots, q, M, prec)
            if sv is None:
                continue
            tot += 1
            nonzero += (sv != 0)
    return tot, nonzero


if __name__ == "__main__":
    mode = sys.argv[1]
    if mode == "checkq":
        for q in map(int, sys.argv[2:]):
            print("q =", q, "signed local points, nonzero symbol vectors:", checkq(q))
    else:
        # contents given as L:d pairs
        cont = {}
        for tok in sys.argv[2:]:
            L, x = tok.split(":")
            cont[int(L)] = int(x)
        bm_test(cont)
