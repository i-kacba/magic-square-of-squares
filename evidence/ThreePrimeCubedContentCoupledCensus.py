"""Inspect the 74 kernel-certified residual profile codes."""
from collections import defaultdict
from pathlib import Path
from math import gcd
from fractions import Fraction
from itertools import combinations

from ThreePrimeCubedContentCensus import (axis_bounds, content_bounds, corner_bounds,
    bounded_candidates, least_upper_bounds, strict_upper)
from ThreePrimeContentCensus import cone_certificate, pareto
from itertools import permutations
import re


def remaining():
    source = Path("ThreePrimeCubedContentReplayCatalogue.lean").read_text(encoding="utf-8")
    data = source.split("def remainingCodes : List ProfileCode := [", 1)[1].split("]", 1)[0]
    profiles = [tuple(f"{int(s):04}" for s in triple)
                for triple in re.findall(r"\((\d+), (\d+), (\d+)\)", data)]
    assert len(profiles) == len(set(profiles)) == 74
    return profiles


def structure(profile):
    i = next(i for i, d in enumerate(profile[0]) if d != "0")
    j, k = (row.index("1") for row in profile[1:])
    kinds = tuple("C" if n < 2 else "E" for n in (i, j, k))
    return kinds[0], "".join(sorted(kinds[1:])), j == k, i in (j, k)


# For each deleted zero direction, retain the indicated integer
# coefficients of one free direction in (x,y,x+y,x-y).
COEFF = ((0, 1, 1, -1), (1, 0, 1, 1), (1, -1, 0, 2), (1, 1, 2, 0))
WIDTHS = (6, 2, 2)


def comparison(profile, at, eliminate):
    """Eliminate one row's unit ratio without forgetting the two signs."""
    base = tuple(tuple(map(int, row)) for row in profile)
    star = base[at].index(1)
    columns = tuple(i for i in range(4) if i != star)
    flip = tuple(base[at][i] == 0 for i in columns)
    powers = tuple(tuple(WIDTHS[row] - base[row][i] if sw else base[row][i]
                         for i, sw in zip(columns, flip)) for row in range(3))
    u, v, w = powers[eliminate]
    g = gcd(v-u,w-u)
    if g == 0:
        return None
    lambdas = ((v-w)//g, (w-u)//g, (u-v)//g)
    left = next(i for i in range(3) if i not in (at, eliminate))
    d = sum(k*i for k, i in zip(lambdas, powers[left]))
    height = sum(k for k, i in zip(lambdas, columns) if abs(COEFF[star][i]) == 2)
    if d < 0:
        d, height = -d, -height
    sign_changes = tuple(i for k, i in zip(lambdas, columns) if k % 2)
    sign_constant = sum(k for k, i, sw in zip(lambdas, columns, flip)
                        if (COEFF[star][i] < 0) != sw) % 2
    return d * 2, height, sign_changes, sign_constant

def new_bounds(p, active, eliminate=False):
    base = tuple(tuple(map(int,r)) for r in p)
    for at in active:
        star = next((i for i in range(4) if 0 < base[at][i] < WIDTHS[at]), None)
        if star is None:
            continue
        columns = tuple(i for i in range(4) if i != star)
        def local(row, col):
            return WIDTHS[row]-base[row][col] if base[at][col]==0 else base[row][col]
        for i,j in combinations(columns,2):
            v = tuple(abs(local(row,i)-local(row,j)) for row in range(3))
            if not any(v):
                continue
            skew = abs(COEFF[star][i]) != abs(COEFF[star][j])
            lhs = tuple((2 if skew else 4) if row==at else -v[row]*(2 if skew else 1)
                        for row in range(3))
            yield lhs, Fraction(1,6) if skew else Fraction(2), ("pair", at, i, j, v, skew)
        if at==0 or not eliminate:
            continue
        for elim in range(3):
            if elim==at:
                continue
            x = comparison(p,at,elim)
            if x is None:
                continue
            power,k,sg,_ = x
            if not power:
                continue
            v=3-at-elim
            lhs = [0]*3
            if k==0:
                lhs[at],lhs[v] = 4,-power//2
                c = Fraction(2)
            else:
                lhs[at],lhs[v] = 2,-power
                c = Fraction(1,6) if abs(k)==1 else Fraction((2**abs(k)+1)**2+1)
            yield tuple(lhs),c,("eliminate",at,elim,power,k,sg)


def certificate(profile, eliminate=False):
    powers = tuple(tuple(map(int, row)) for row in profile)
    rows = (*content_bounds(powers), *corner_bounds(powers), *axis_bounds(powers),
            *new_bounds(profile, (1, 2), eliminate))
    bounds = pareto(tuple({(a, c): (a, c, term) for a, c, term in rows}.values()))
    return cone_certificate(bounds), bounds


def twice_starred(profile):
    return all("1" in row for row in profile[1:])


def replay_row(profile, cert):
    def boolean(value):
        return "true" if value else "false"

    def vector(items):
        return "![" + ",".join(map(boolean, items)) + "]"

    terms = []
    for term, weight, _, _ in cert:
        if isinstance(term, str):
            continue
        kind, *data = term
        if kind == "pair":
            at, i, j, degrees, _ = data
            marker = profile[at].index("1")
            atom = f".pair ⟨{boolean(at == 2)}, {marker}, {i}, {j}, {degrees[0]}, {degrees[3-at]}⟩"
        elif kind == "corner":
            i, j = data
            atom = f".axis (.corner {i} {boolean(j)})"
        elif kind == "content":
            omit, mask, (u, v, w), sides = data
            flips = vector(mask >> i & 1 for i in range(3))
            atom = f".axis (.content ⟨{omit}, {flips}, {vector(sides)}, {u}, {v}, {w}⟩)"
        else:
            assert kind in ("axis", "level2")
            sharp = kind == "axis"
            deleted, mask, i, j, k, beta, gamma, n = data
            alpha = 3 - beta - gamma
            kept = [l for l in range(4) if l != deleted]
            flips = tuple(mask >> l & 1 for l in range(3))

            def index(col, row):
                a = int(profile[row][kept[col]])
                return WIDTHS[row] - a if flips[col] else a

            weighted = deleted < 2 and (i == 0 or j == 0)
            if weighted and j == 0:
                i, j = j, i
            flip_c = index(i, gamma) < index(j, gamma)

            def c_index(col):
                a = index(col, gamma)
                return WIDTHS[gamma] - a if flip_c else a

            if sharp and c_index(i) != WIDTHS[gamma]:
                i, j = j, i
                flip_c = not flip_c
            common = c_index(i) == WIDTHS[gamma]
            assert c_index(i) - c_index(j) == n
            assert common or c_index(j) == 0
            order = list(permutations(range(3))).index((alpha, beta, gamma))
            sides = vector((index(i, alpha) == 0, index(i, beta) == 0, flip_c))
            flags = ", ".join(map(boolean, (common, weighted, sharp)))
            atom = (f".axis (.axis ⟨{deleted}, {vector(flips)}, {i}, {j}, {k}, "
                    f"{order}, {sides}, {WIDTHS[gamma]-n}, {n}, {flags}⟩)")
        terms.append(f"[{atom}]" if weight == 1 else f"List.replicate {weight} ({atom})")
    p, q, r = map(int, profile)
    return f"  ⟨({p}, {q}, {r}), {' ++ '.join(terms)}⟩"


def classify():
    for profile in remaining():
        if not twice_starred(profile):
            continue
        cert, bounds = certificate(profile)
        if cert:
            print("/".join(profile), "EXCLUDED", cert, flush=True)
            print(replay_row(profile, cert), flush=True)
            continue
        uppers = least_upper_bounds(bounds)
        limits = [strict_upper(b[0], b[1]) if b else None for b in uppers]
        if all(u is not None for u in limits):
            print("/".join(profile), "BOUNDED", limits,
                  bounded_candidates(limits, bounds), uppers, flush=True)
        else:
            print("/".join(profile), "OPEN", flush=True)


if __name__ == "__main__":
    import sys
    if "--bounds" in sys.argv:
        classify()
        sys.exit()
    groups = defaultdict(list)
    for p in remaining():
        if twice_starred(p):
            groups[structure(p)].append("/".join(p))
    assert sum(map(len, groups.values())) == 38
    for signature, profiles in sorted(groups.items(), key=lambda item: (-len(item[1]), item[0])):
        print(len(profiles), signature)
        for label in profiles:
            p = label.split("/")
            print(label, "P:", comparison(p,1,2), comparison(p,2,1),
                  "lower:", comparison(p,1,0), comparison(p,2,0))
