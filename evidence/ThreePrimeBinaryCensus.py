"""Audit binary columns as projective ternary vectors, keeping the physical pairs.

The 28 names are the forms in Sections 5--15 of the Schwarz three-block note.
Forward generation uses no representatives. Backward generation validates that
each orbit has exactly one named representative. Digits 0 and 1 choose the
two extreme orientations, and a star is balanced.
"""
from itertools import combinations, permutations, product

NAMES = """
*000/*011/0*01
00*0/00*1/010*
*000/*010/00*1
*000/1*01/00*1
*000/00*1/10*1
*000/00*1/101*
0000/0001/*010
0000/0001/01*0
0000/0100/*001
0000/0100/00*1
0000/*001/*010
0000/*001/*011
0000/01*0/01*1
0000/00*1/01*0
0000/0011/*001
0000/0101/*001
0000/0011/01*0
0000/0101/00*1
0000/*001/0*10
0000/*001/0*11
0000/*001/01*0
0000/*001/01*1
0000/*010/00*1
0000/*010/01*0
0000/*011/00*1
0000/*011/01*1
0000/00*1/010*
0000/01*0/011*
""".split()
FULL = "0000/0011/0101"

def project(v):
    return max(v, tuple(-x for x in v))

def pairs(cols):
    return tuple(sorted(cols[:2]) + sorted(cols[2:]))

VECTORS = sorted({project(v) for v in product((-1, 0, 1), repeat=3) if any(v)})
BASES = [(p, (1, a, b)) for p in permutations(range(3))
         for a, b in product((-1, 1), repeat=2)]

def read(name):
    return [project(tuple({"0": -1, "1": 1, "*": 0}[ch] for ch in col))
            for col in zip(*name.split("/"))]

def orbit(cols):
    return {pairs([project(tuple(sign[i]*v[p[i]] for i in range(3))) for v in cols])
            for p, sign in BASES}

def coherent(tri):
    return any(all(all(k == 0 or k == row[i] for i, k in enumerate(v)) or
                   all(k == 0 or k == -row[i] for i, k in enumerate(v)) for v in tri)
               for row in product((-1, 1), repeat=3))

def run():
    names = {}
    for name in [FULL] + NAMES:
        for cols in orbit(read(name)):
            assert cols not in names, (name, names.get(cols))
            names[cols] = name
    seen = set()
    residual = {}
    for corners in combinations(VECTORS, 2):
        for edges in combinations((v for v in VECTORS if v not in corners), 2):
            cols = corners + edges
            if any(row.count(0) > 1 for row in zip(*cols)):
                continue
            coherent_omits = []
            for o in range(4):
                t = cols[:o] + cols[o+1:]
                if coherent(t):
                    coherent_omits.append((o, any(all(row) for row in zip(*t))))
            if not coherent_omits:
                seen.add(cols)
            elif not any(full or o >= 2 for o, full in coherent_omits):
                label = min(orbit(cols))
                residual[label] = tuple(coherent_omits)
    assert seen == set(names)
    print(f"{len(VECTORS)} projective nonzero columns; {len(seen)} labeled-row, unordered-pair signatures")
    print(f"{len(set(names.values()))} disjoint orbits; {len(NAMES)} after the all-unit exclusion")
    for name in [FULL]+NAMES:
        print(name, len(orbit(read(name))))
    print("Coherent classes missed after imposing all full-block deletions and both 111 deletions:", len(residual))
    for k in sorted(residual):
        print("/".join("".join({-1:"0",0:"*",1:"1"}[x] for x in row) for row in zip(*k)), residual[k])

if __name__ == "__main__":
    run()
