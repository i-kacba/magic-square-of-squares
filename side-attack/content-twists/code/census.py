"""Census of content twists: contents supported on primes < 200, at most two non-primitive lines.

For every pattern {L: d_L} (d_L squarefree, prime factors in the admissible set of the line
type, at most `maxk` prime factors, pairwise coprime) build the twist class of a positive board
(c_L = d_L * 2^eps_L, eps forced on row0/col0 by the contents mod 4, K4 part 0 -- the eight K4
cuts are one S-orbit, i.e. isomorphic twists), decide local solubility everywhere and the
geometric type:
  'par'  : all non-primitive lines in one parallel class of index rows (or columns)
           -> degenerate points possible only from the conics (see conic.py);
  'none' : a non-primitive diagonal/antidiagonal, or lines in two directions
           -> no degenerate rational point (theorem: degenerate rational points = 128 conics).
Writes census.tsv.
"""
import sys
from itertools import combinations
from core import *
from localdata import *

PR = [p for p in range(5, 200) if all(p % q for q in range(2, p))]
ADM = {}
for L in range(8):
    if L in CENTRAL:
        ADM[L] = [p for p in PR if p % 4 == 1]
    elif L in DIAGS:
        ADM[L] = [p for p in PR if p % 8 == 1]
    else:
        ADM[L] = [p for p in PR if p % 8 in (1, 7)]


def contents_for(L, maxk):
    out = [(p,) for p in ADM[L]]
    if maxk >= 2:
        out += list(combinations(ADM[L], 2))
    return out


def eps_forced(d):
    e = [0] * 8
    e[1] = int((d[3] - d[5]) % 4 != 0)   # row0 endpoints = index edges (0,-1),(0,1): midpoints of cols -1,+1
    e[4] = int((d[0] - d[2]) % 4 != 0)   # col0 endpoints = index edges (-1,0),(1,0): midpoints of rows -1,+1
    return e


def gtype(lines):
    if any(L in DIAGS for L in lines):
        return "none"
    if all(L in (0, 1, 2) for L in lines) or all(L in (3, 4, 5) for L in lines):
        return "par"
    return "none"


def run(maxk1, maxk2, out):
    f = open(out, "w")
    f.write("nlines\tlines\tcontents\ttype\tELS\tfails\n")
    stats = {}
    # one line
    for L in range(8):
        for ps in contents_for(L, maxk1):
            d = [1] * 8
            d[L] = 1
            for p in ps:
                d[L] *= p
            c = board_class_vector(d, eps_forced(d))
            fl = local_report(c, {L: d[L]})
            t = gtype([L])
            f.write(f"1\t{LNAME[L]}\t{d[L]}\t{t}\t{int(not fl)}\t{','.join(fl)}\n")
            k = (1, LNAME[L], t, len(ps))
            s = stats.setdefault(k, [0, 0]); s[0] += 1; s[1] += (not fl)
    # two lines
    for L1, L2 in combinations(range(8), 2):
        for ps1 in contents_for(L1, maxk2):
            for ps2 in contents_for(L2, maxk2):
                if set(ps1) & set(ps2):
                    continue
                d = [1] * 8
                for p in ps1:
                    d[L1] *= p
                for p in ps2:
                    d[L2] *= p
                c = board_class_vector(d, eps_forced(d))
                fl = local_report(c, {L1: d[L1], L2: d[L2]})
                t = gtype([L1, L2])
                f.write(f"2\t{LNAME[L1]}+{LNAME[L2]}\t{d[L1]},{d[L2]}\t{t}\t{int(not fl)}\t{','.join(fl)}\n")
                k = (2, LNAME[L1] + "+" + LNAME[L2], t, max(len(ps1), len(ps2)))
                s = stats.setdefault(k, [0, 0]); s[0] += 1; s[1] += (not fl)
    f.close()
    return stats


if __name__ == "__main__":
    # python3 census.py 2 2 census_k2.tsv   (about 2 minutes; the full table is ~36 MB)
    maxk1, maxk2 = int(sys.argv[1]), int(sys.argv[2])
    stats = run(maxk1, maxk2, sys.argv[3])
    for k in sorted(stats):
        print(k, "total", stats[k][0], "ELS", stats[k][1])
    # the everywhere locally soluble classes, used by conic.py, ranks.py, apply_law.py
    with open(sys.argv[3]) as fi, open("tables/census_els.tsv", "w") as fo:
        for i, line in enumerate(fi):
            if i == 0 or line.split("\t")[4] == "1":
                fo.write(line)
