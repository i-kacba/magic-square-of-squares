# For a primitive board whose eight progressions (x^2, y^2, z^2) are all primitive and whose
# roots are positive, g_L = 2y + x + z is either 4 p^2 (type 0) or 2 s^2 with s odd (type 1).
# The type vector in {0,1}^8 is a global invariant.  For each prime l we compute the set T_l of
# type vectors compatible with some point of the board surface modulo a power of l
# (all local sign choices of the roots allowed).  A global board needs a vector in every T_l.
import sys
from itertools import product

LINES = [((-1, 0), (0, 0), (1, 0)), ((0, -1), (0, 0), (0, 1)),
         ((-1, -1), (0, 0), (1, 1)), ((-1, 1), (0, 0), (1, -1)),
         ((-1, -1), (-1, 0), (-1, 1)), ((1, -1), (1, 0), (1, 1)),
         ((-1, -1), (0, -1), (1, -1)), ((-1, 1), (0, 1), (1, 1))]
CELLS = [(i, j) for i in (-1, 0, 1) for j in (-1, 0, 1)]
IDX = {c: k for k, c in enumerate(CELLS)}
LIDX = [tuple(IDX[c] for c in L) for L in LINES]

def expand(pattern):
    # pattern: list of 0, 1 or None (wildcard) -> set of bitmasks
    out = [0]
    for k, v in enumerate(pattern):
        if v is None:
            out = out + [o | (1 << k) for o in out]
        elif v:
            out = [o | (1 << k) for o in out]
    return out

def T_odd(l):
    sq = {}
    for r in range(l):
        sq.setdefault(r * r % l, []).append(r)
    chi = lambda v: 1 if (v % l) in sq else -1
    chi2 = chi(2)
    T = set()
    for m in range(l):
        for a in range(l):
            for b in range(l):
                if (m, a, b) == (0, 0, 0):
                    continue
                opts = []
                for (i, j) in CELLS:
                    v = (m + i * a + j * b) % l
                    if v not in sq:
                        opts = None; break
                    opts.append(sq[v])
                if opts is None:
                    continue
                for roots in product(*opts):
                    pat = []
                    for (ix, iy, iz) in LIDX:
                        g = (2 * roots[iy] + roots[ix] + roots[iz]) % l
                        if g == 0:
                            pat.append(None)
                        else:
                            c = chi(g)
                            # type 0: g = square -> chi = 1 ; type 1: g = 2*square -> chi = chi(2)
                            if chi2 == 1:
                                pat.append(None if c == 1 else "bad")
                            else:
                                pat.append(0 if c == 1 else 1)
                    if "bad" in pat:
                        continue
                    T.update(expand(pat))
                    if len(T) == 256:
                        return T
    return T

def T_three():
    M = 27
    sqr = {}
    for r in range(M):
        if r % 3:
            sqr.setdefault(r * r % M, []).append(r)
    T = set()
    for m in sqr:
        for a in range(0, M, 3):
            for b in range(0, M, 3):
                opts = []
                for (i, j) in CELLS:
                    v = (m + i * a + j * b) % M
                    if v not in sqr:
                        opts = None; break
                    opts.append(sqr[v])
                if opts is None:
                    continue
                for roots in product(*opts):
                    pat = []
                    for (ix, iy, iz) in LIDX:
                        g = (2 * roots[iy] + roots[ix] + roots[iz]) % M
                        if g % 3:
                            pat.append(0 if g % 3 == 1 else 1)
                        elif g % 9:
                            pat.append("bad")
                        elif g % 27:
                            pat.append(0 if (g // 9) % 3 == 1 else 1)
                        else:
                            pat.append(None)
                    if "bad" in pat:
                        continue
                    T.update(expand(pat))
    return T

def T_two():
    M = 64
    sqr = {}
    for r in range(1, M, 2):
        sqr.setdefault(r * r % M, set()).add(r % 32)
    T = set()
    for m in sqr:
        for a in range(0, M, 8):
            for b in range(0, M, 8):
                opts = []
                for (i, j) in CELLS:
                    v = (m + i * a + j * b) % M
                    if v not in sqr:
                        opts = None; break
                    opts.append(sorted(sqr[v]))
                if opts is None:
                    continue
                for roots in product(*opts):
                    pat = []
                    for (ix, iy, iz) in LIDX:
                        g = (2 * roots[iy] + roots[ix] + roots[iz]) % 32
                        if g in (2, 18):
                            pat.append(1)
                        elif g in (4, 16, 0):
                            pat.append(0)
                        else:
                            pat.append("bad")
                    if "bad" in pat:
                        continue
                    T.update(expand(pat))
    return T

sets = {2: T_two(), 3: T_three()}
for l in (5, 7, 11, 13, 17, 19, 29, 37):
    sets[l] = T_odd(l)
inter = set(range(256))
for l in sorted(sets):
    inter &= sets[l]
    print("l = %2d : |T_l| = %3d   running intersection = %3d" % (l, len(sets[l]), len(inter)))
print("surviving type vectors (bit k = 1 means line k is of type 2s^2):")
for v in sorted(inter):
    print("   ", format(v, "08b")[::-1], " number of type-1 lines:", bin(v).count("1"))
