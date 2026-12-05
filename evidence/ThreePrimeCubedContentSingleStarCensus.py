"""Inspect the 36 one-star classes by eliminating the free row's phase."""
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import re


def remaining():
    src = Path("ThreePrimeCubedContentCoupledRemaining.lean").read_text()
    table = src.split("theorem catalogue_exact : remaining =", 1)[1].split("]", 1)[0]
    codes = [tuple(f"{int(s):04}" for s in row)
             for row in re.findall(r"\((\d+), (\d+), (\d+)\)", table)]
    assert len(codes) == len(set(codes)) == 36
    return codes


def structure(code):
    p, q, r = code
    if "1" in r:
        q, r = r, q
    a = next(i for i, t in enumerate(p) if t != "0")
    b = q.index("1")
    return a < 2, b < 2, a == b


def phase_exponents(code):
    p, q, r = code
    if "1" in r:
        q, r = r, q
    assert "1" in q and "1" not in r
    return tuple(((2*int(a)-6)*(1-int(c)), (2*int(b)-2)*(1-int(c)))
                 for a, b, c in zip(p, q, r))


def polynomial(code, signs):
    from sympy import symbols, expand, factor_list
    x, y = symbols("X Y")
    es = phase_exponents(code)
    z = [sgn * x**a * y**b for sgn, (a, b) in zip(signs, es)]
    zc = [sgn * x**(-a) * y**(-b) for sgn, (a, b) in zip(signs, es)]
    U = z[2]-z[0]-z[1]
    V = z[3]-z[0]+z[1]
    Uc = zc[2]-zc[0]-zc[1]
    Vc = zc[3]-zc[0]+zc[1]
    poly = expand((U*Vc-V*Uc)*x**12*y**4)
    if poly == 0:
        return ()
    return tuple(str(f) for f, m in factor_list(poly)[1] if f not in (x,y))

def determinant_terms(code, signs):
    es = phase_exponents(code)
    U, V = (-1,-1,1,0), (-1,1,0,1)
    terms = Counter()
    for i, j in product(range(4), repeat=2):
        a,b = (x-y for x, y in zip(es[i], es[j]))
        terms[a,b] += (U[i]*V[j]-V[i]*U[j])*signs[i]*signs[j]
    return {e:c for e,c in terms.items() if c}


def leading_face(terms, axis):
    levels = sorted({e[axis] for e in terms}, reverse=True)
    hi = levels[0]
    face = {e[1-axis]:c for e,c in terms.items() if e[axis] == hi}
    least = min(face)
    face = tuple((degree-least, c) for degree,c in sorted(face.items()))
    if face[0][1] < 0:
        face = tuple((degree,-c) for degree,c in face)
    return (hi-levels[1] if len(levels) > 1 else 0), face

def face_bounds(code):
    from fractions import Fraction
    star_row = 2 if "1" in code[2] else 1
    for axis in (0,1):
        faces = {leading_face(v,axis) for s in product((1,-1),repeat=3)
                 if (v := determinant_terms(code, (1,*s)))}
        if not faces or not all(len(f)==2 and abs(f[0][1])==abs(f[1][1]) for _,f in faces):
            continue
        gap=min(g for g,f in faces)
        degree=max(f[1][0] for _,f in faces)
        vec=[0]*3
        vec[(0,star_row)[axis]]=2*gap
        vec[(star_row,0)[axis]]=-degree
        yield tuple(vec),Fraction(1),("same-face",axis,gap,degree)


def proposed_bounds(codes):
    from ThreePrimeCubedContentCoupledCensus import new_bounds, certificate
    from ThreePrimeContentCensus import cone_certificate, pareto
    for code in codes:
        q = 2 if "1" in code[2] else 1
        new = tuple(face_bounds(code))
        pair = tuple(b for b in new_bounds(code,(1,2)) if b[2][4][3-q]==0)
        cert = cone_certificate((*new,*pair))
        if cert:
            print("/".join(code), "FACE ONLY", cert, flush=True)
            continue
        base,bounds = certificate(code)
        if base:
            print("/".join(code), "COMBINED", base, flush=True)
            continue
        rows = pareto(tuple({(a,c):(a,c,term) for a,c,term in (*bounds,*new)}.values()))
        cert = cone_certificate(rows)
        print("/".join(code), "COMBINED" if cert else "OPEN", cert, flush=True)

def replay_proposals():
    from ast import literal_eval
    from ThreePrimeCubedContentCoupledCensus import replay_row
    filename = "logs/ThreePrimeCubedContentSingleStarFaceBounds.log"
    for line in Path(filename).read_text().splitlines():
        if " COMBINED " in line:
            label, row = line.split(" COMBINED ", 1)
            cert = literal_eval(row)
            if not any(term[0] == "same-face" for term, _, _, _ in cert):
                print(replay_row(label.split("/"), cert), flush=True)


if __name__ == "__main__":
    import sys
    if "--replay" in sys.argv:
        replay_proposals()
        sys.exit()
    if "--bounds" in sys.argv:
        proposed_bounds(remaining())
        sys.exit()
    groups = defaultdict(list)
    for code in remaining():
        groups[structure(code)].append(code)
    for key, codes in sorted(groups.items(), key=lambda item: (-len(item[1]), item[0])):
        print(key, len(codes), flush=True)
        for code in codes:
            print("/".join(code), phase_exponents(code), flush=True)
            if "--faces" in sys.argv:
                print(sorted({(leading_face(terms, 0), leading_face(terms, 1))
                              for bits in product((1,-1), repeat=3)
                              if (terms := determinant_terms(code, (1,*bits)))}), flush=True)
            if "--factor" in sys.argv:
                for bits in product((1,-1), repeat=3):
                    signs = (1,*bits)
                    print(signs, polynomial(code, signs), flush=True)
