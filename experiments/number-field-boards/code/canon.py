"""Canonicalise and deduplicate zoo kernel output.

Input lines: tag m S D ncl sf0..sf8.  Canonical form of a board under the dihedral
symmetries of the grid and the global sign: m > 0, 0 < S < D (S, D = sorted |S|, |D|).
usage: python3 canon.py [--max N] files...   -> prints canonical rows, sorted, unique
"""
import sys
from math import gcd


def canon(m, S, D):
    g = gcd(gcd(m, S), D)
    m, S, D = m // g, S // g, D // g
    if m < 0:
        m, S, D = -m, -S, -D
    S, D = sorted((abs(S), abs(D)))
    return m, S, D


def cells(m, S, D):
    return [m + i * S + j * D for i in (-1, 0, 1) for j in (-1, 0, 1)]


def load(files, maxN=None):
    out = {}
    for f in files:
        for line in open(f):
            p = line.split()
            if len(p) < 5 or p[0] not in ("tri", "line", "brute", "pairs"):
                continue
            m, S, D = map(int, p[1:4])
            c = canon(m, S, D)
            if maxN is not None and max(abs(v) for v in cells(*c)) > maxN:
                continue
            out.setdefault(c, int(p[4]))
    return out


if __name__ == "__main__":
    args = sys.argv[1:]
    maxN = None
    if args and args[0] == "--max":
        maxN = int(args[1]); args = args[2:]
    z = load(args, maxN)
    for c in sorted(z, key=lambda t: (max(abs(v) for v in cells(*t)), t)):
        print(*c, z[c])
