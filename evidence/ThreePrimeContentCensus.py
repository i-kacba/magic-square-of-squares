"""Exact monomial census for the named three-prime layouts."""
import json
import re
from fractions import Fraction
from itertools import combinations, permutations, product
from math import exp, gcd, isqrt, log, prod
from pathlib import Path
import sys

BLOCKS = (2,1,1)
E = (4,2,2)


def text(name):
    return Path(name + ".lean").read_text()


def section(source, name):
    return re.search(r"\bdef "+name+r"[^[]*\[([^]]*)\]", source, re.S)[1]


def catalogue():
    pairs = re.findall(r'\((\d+),\s*"(I[02]:[01*]+/[01*]+/[01*]+)"\)', text("ThreePrimeResidualAuditCensus"))
    result = [(int(k),name) for k,name in pairs]
    assert len(result) == len(set(k for k,_ in result)) == 134
    return result


def keys():
    residual = set(map(int,re.findall(r"\d+",section(text("ThreePrimeResidualAuditCone"),"residual"))))
    old = set(map(int,re.findall(r"\d+",section(text("ThreePrimeAlignedCorner"),"lowerAlignedKeys"))))
    for label in ("EEE","CCC","ECC"):
        chunk = section(text("ThreePrimeResidualAuditStageOne"+label),"stageOne"+label)
        old.update(map(int,re.findall(r"\((\d+),",chunk)))
    descent = int(re.search(r"def descentKey[^=]*=\s*(\d+)",text("ThreePrimeResidualAuditCone"))[1])
    old.update((389,471,descent,2155))
    assert len(residual) == 16 and len(old) == 27 and not residual & old
    return residual,old


def word_weights(name):
    marker = int(name[1])
    first, second, third = name[3:].split("/")
    assert first == "0000"
    digits = {"0": -1,"1": 1,"*": 0}
    return ((tuple(-1 if j == marker else -2 for j in range(4))),
            tuple(map(digits.__getitem__,second)),tuple(map(digits.__getitem__,third)))


def deletion_rows(weights):
    for omit in range(4):
        kept = tuple(j for j in range(4) if j != omit)
        for mask in range(8):
            signs = [1-2*((mask>>i)&1) for i in range(3)]
            minima = tuple(tuple(min(k+side*s*w[j] for s,j in zip(signs,kept))
                                 for side in (1,-1)) for k,w in zip(BLOCKS,weights))
            exponents = tuple(map(max,minima))
            yield dict(omit=omit,mask=mask,minima=minima,exponents=exponents,
                       lhs=tuple(2*a-b for a,b in zip(exponents,E)),
                       rhs=2 if omit < 2 else 3)


def corner_rows(weights):
    for i,(k,w) in enumerate(zip(BLOCKS,weights)):
        for j in (0,1):
            if abs(w[j]) < k and all(abs(w[t]) == k for t in range(4) if j != t):
                a = tuple(4*k+8 if v == i else -2*E[v] for v in range(3))
                yield (a,Fraction(4),f"corner row {i} column {j}")


def atom_rows(rows):
    by_lhs = {}
    for row in rows:
        lhs = row["lhs"]
        label = f'delete {row["omit"]} mask {row["mask"]}'
        b = (lhs,Fraction(row["rhs"]),label)
        eligible = by_lhs.get(lhs)
        if eligible is None or b[1] < eligible[1]:
            by_lhs[lhs] = b
    return tuple(b for b in by_lhs.values() if any(v > 0 for v in b[0]))


def pareto(bounds):
    return tuple(b for b in bounds if not any(
        c != b and c[1] <= b[1] and all(x >= y for x,y in zip(c[0],b[0]))
        and (c[0] != b[0] or c[1] != b[1]) for c in bounds))


def det(rows):
    if not rows:
        return 1
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in rows[1:]])
               for j,x in enumerate(rows[0]) if x)


def cone_certificate(bounds):
    floors = tuple((tuple(-int(i == j) for j in range(3)),Fraction(1,5),f"floor {i}")
                   for i in range(3))
    all_rows = (*bounds,*floors)
    for count in range(1,5):
        for chosen in combinations(all_rows,count):
            if all(x in floors for x in chosen):
                continue
            for coords in combinations(range(3),count-1):
                matrix = [[b[0][i] for b in chosen] for i in coords]
                v = [(-1)**j*det([row[:j]+row[j+1:] for row in matrix]) for j in range(count)]
                if not v[0]:
                    continue
                if v[0] < 0:
                    v = [-x for x in v]
                if not all(x > 0 for x in v):
                    continue
                if any(sum(m*b[0][i] for m,b in zip(v,chosen)) for i in range(3)):
                    continue
                g = gcd(*v)
                v = [x//g for x in v]
                rhs = prod(b[1]**m for b,m in zip(chosen,v))
                if rhs <= 1:
                    return [(b[2],m,b[0],str(b[1])) for b,m in zip(chosen,v)]
    return None


def meets(t,b):
    lhs, rhs, _ = b
    numerator = prod(x**a for x,a in zip(t,lhs) if a > 0)
    denominator = prod(x**(-a) for x,a in zip(t,lhs) if a < 0)
    return numerator*rhs.denominator < denominator*rhs.numerator


def witness(bounds):
    primes = [p for p in range(5,1000,4)
              if all(p%d for d in range(2,isqrt(p)+1))]
    for m in range(2,len(primes)):
        z = primes[m]
        for x,y in combinations(primes[:m],2):
            for t in permutations((x,y,z)):
                if all(meets(t,b) for b in bounds):
                    return ("split primes",t)
    for m in range(1,32):
        for ab in product(range(1,m+1),repeat=2):
            for d in range(3):
                exponents = ab[:d]+(m,)+ab[d:]
                if all(sum(x*y for x,y in zip(exponents,b[0])) <= 0 for b in bounds):
                    t = tuple(5**x for x in exponents)
                    assert all(meets(t,b) for b in bounds)
                    return ("integer",t)
    return None


def rational_witness(bounds):
    # A vertex of the log polyhedron with tightened strict constants is
    # only a proposal. We verify the resulting rational point exactly.
    floors = [tuple(-int(i == j) for j in range(3)) for i in range(3)]
    for slack in (0.01,0.0001,0.000001):
        halfspaces = [(a,log(c)-slack) for a,c,_ in bounds]
        halfspaces += [(a,-log(5)) for a in floors]
        for chosen in combinations(halfspaces,3):
            matrix = [list(a) for a,_ in chosen]
            d = det(matrix)
            if not d:
                continue
            rhs = [c for _,c in chosen]
            coordinates = [det([row[:j]+[c]+row[j+1:] for row,c in zip(matrix,rhs)])/d
                           for j in range(3)]
            if max(coordinates) > 400:
                continue
            point = tuple(max(Fraction(5), Fraction(exp(x)).limit_denominator(10**7))
                          for x in coordinates)
            if all(meets(point,b) for b in bounds):
                return ("rationals at least five",tuple(map(str,point)))
    return None


def main():
    residual,old = keys()
    results = []
    for key,name in catalogue():
        weights = word_weights(name)
        census = list(deletion_rows(weights))
        content = pareto(atom_rows(census))
        corners = tuple(corner_rows(weights))
        bounds = (*content,*corners)
        certificate = cone_certificate(bounds)
        proof = certificate if certificate else (witness(bounds) or rational_witness(bounds))
        if proof and not certificate:
            t = tuple(map(Fraction,proof[1]))
            assert all(x >= 5 for x in t)
            assert all(meets(t,(row["lhs"],Fraction(row["rhs"]),"")) for row in census)
            assert all(meets(t,b) for b in corners)
        category = "residual" if key in residual else "old" if key in old else "unresolved"
        print(key,name,category,"excluded" if certificate else "feasible" if proof else "undecided",
              proof,flush=True)
        results.append(dict(key=key,name=name,category=category,
                            common=census,content=[(a,str(c),s) for a,c,s in content],
                            corners=[(a,str(c),s) for a,c,s in corners],
                            certificate=certificate,witness=proof if not certificate else None))
    counts = {(cat,kind):sum(r["category"]==cat and bool(r[kind]) for r in results)
              for cat in ("residual","old","unresolved") for kind in ("certificate","witness")}
    print(counts,flush=True)
    by_certificate = [r["key"] for r in results if r["certificate"]]
    stage_two = set(map(int,re.findall(r"\((\d+),",section(text("ThreePrimeStageTwo"),"stageTwo"))))
    assert len(stage_two) == 27 and not stage_two & residual
    novel = set(by_certificate)-old
    print("New excluded keys:",sorted(novel),flush=True)
    print("Overlap with StageTwo:",sorted(novel & stage_two),flush=True)
    print("New keys outside StageTwo:",sorted(novel-stage_two),flush=True)
    for result in results:
        result["outside_stage_two"] = result["key"] in novel-stage_two
    assert all(r["certificate"] or r["witness"] for r in results)
    Path("ThreePrimeContentCensus.json").write_text(json.dumps(results,separators=(",",":"))+"\n")

def emit_rows():
    rows = json.loads(Path("ThreePrimeContentCensus.json").read_text())
    def vec(bits):
        return "![" + ",".join("true" if b else "false" for b in bits) + "]"
    for r in rows:
        if not r["outside_stage_two"]:
            continue
        terms = []
        for label, count, _, _ in r["certificate"]:
            parts = label.split()
            if parts[0] == "floor":
                continue
            if parts[0] == "corner":
                term = f".corner {parts[2]} {'true' if parts[-1]=='1' else 'false'}"
            else:
                omit,mask = int(parts[1]),int(parts[3])
                c = next(row for row in r["common"] if row["omit"] == omit and row["mask"] == mask)
                flips = vec((mask>>i)&1 for i in range(3))
                sides = vec(b>a for a,b in c["minima"])
                exps = " ".join(map(str,c["exponents"]))
                term = f".content {omit} {flips} {sides} {exps}"
            terms.append(f"[{term}]" if count == 1 else f"List.replicate {count} ({term})")
        print(f'  ⟨{r["key"]}, "{r["name"]}", '+" ++ ".join(terms)+"⟩,")


if __name__ == "__main__":
    if sys.argv[1:] == ["--lean-rows"]:
        emit_rows()
    else:
        main()
