"""Replay the pinned p²qr signature census and test its strict monomial cones by integer minors."""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations
from math import gcd, lcm, prod
from pathlib import Path
import ast
import json
import re
import sys
import tempfile
import urllib.request

PIN = "d35c18fd28ed6606e3d0c26c833c2fc2f8c73491"
BASE = f"https://raw.githubusercontent.com/uwe-schwarz/magic-squares-of-squares/{PIN}/research/"
FILES = ("three_block_signatures", "three_block_squarefree", "three_block_p2qr_signatures",
         "p2qr_monomial_filter", "test_three_block_p2qr_signatures", "test_p2qr_monomial_filter")
CONSTANTS = (2, 3, 241, 433, 1201, 4201)
FLOORS = (5, 5, 5)

def fetch(path):
    with urllib.request.urlopen(BASE + path, timeout=40) as f:
        return f.read()

def det(cols):
    if not cols:
        return 1
    if len(cols)==1:
        return cols[0][0]
    if len(cols)==2:
        (a,b),(c,d)=cols
        return a*d-b*c
    (a,b,c),(d,e,f),(g,h,i)=cols
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

@lru_cache(maxsize=250000)
def positive_rays(vectors):
    # All positive support-minimal rays of lambda>=0, lambda A>=0.
    k=len(vectors)
    result=set()
    for active in combinations(range(3), k-1):
        m=[tuple(v[t] for t in active) for v in vectors]
        u=tuple((-1)**i * det(m[:i]+m[i+1:]) for i in range(k))
        if all(v<0 for v in u):
            u=tuple(-v for v in u)
        if not all(v>0 for v in u):
            continue
        g=gcd(*u)
        u=tuple(v//g for v in u)
        total=tuple(sum(w*v[t] for w,v in zip(u,vectors)) for t in range(3))
        if min(total)>=0:
            result.add((u,total))
    return sorted(result)

def ray_witness(bounds,floors):
    # All published constants are half-integral exponent vectors. Double every inequality.
    integral=[(name,tuple(v),tuple(int(2*e) for e in c)) for name,v,c in bounds]
    assert all(2*a==b for (_,_,c),(_,_,d) in zip(bounds,integral) for a,b in zip(c,d))
    for k in range(1,5):
        for rows in combinations(integral,k):
            for ws,v in positive_rays(tuple(b[1] for b in rows)):
                exps=[sum(w*b[2][t] for w,b in zip(ws,rows)) for t in range(6)]
                left=prod(n**(2*e) for n,e in zip(floors,v))*prod(n**max(0,-e) for n,e in zip(CONSTANTS,exps))
                right=prod(n**max(0,e) for n,e in zip(CONSTANTS,exps))
                if left>=right:
                    return {"terms":[[b[0],w,list(b[1]),list(b[2])] for w,b in zip(ws,rows)],
                            "floors":list(floors),"twice_output":[2*x for x in v],
                            "twice_constant":exps,"lower":str(left),"upper":str(right)}
    return None

def orbit_key(matrix):
    m=next(j for j,v in enumerate(matrix[0]) if abs(v)==1)
    assert m in (0,2) and all(t<0 for t in matrix[0])
    def encode(row):
        n=sum((v+1)*3**(3-i) for i,v in enumerate(row))
        return min(n,80-n)
    def pair(rows):
        a,b=sorted(map(encode,rows))
        return 41*(41*(m//2)+a)+b
    sigma=(0,1,3,2) if m==0 else (1,0,2,3)
    return min(pair(matrix[1:]),pair([[r[j] for j in sigma] for r in matrix[1:]]))

def check_lean_data(ledger):
    census=Path("ThreePrimeResidualAuditCensus.lean").read_text()
    pairs=re.findall(r'\((\d+),"(I[02]:[^"]+)"\)',census)
    keys={r["class"]:orbit_key(r["matrix"]) for r in ledger}
    assert sorted((int(k),n) for k,n in pairs)==sorted((k,n) for n,k in keys.items())
    cone=Path("ThreePrimeResidualAuditCone.lean").read_text()
    atoms=[(json.loads(a),json.loads(b)) for a,b in re.findall(r'⟨!(\[[\d,\-]+\]), !(\[[\d,\-]+\])⟩',cone)]
    entries={int(k):(json.loads(f),[atoms[i] for i in json.loads(indices)])
             for k,f,indices in re.findall(r'entry (\d+) !(\[[\d,]+\]) (\[[\d,]+\])',cone)}
    expected={}
    for row in ledger:
        if c:=row.get("certificate"):
            terms=[([2*e for e in v],d) for _,w,v,d in c["terms"] for _ in range(w)]
            expected[keys[row["class"]]]=(c["floors"],terms)
    assert entries==expected and len(entries)==117
    residual=json.loads(re.search(r'def residual : List ℕ := (\[[\d,]+\])',cone)[1])
    descent=int(re.search(r'def descentKey := (\d+)',cone)[1])
    assert sorted(residual)==sorted(keys[r["class"]] for r in ledger if r["stage"]==0)
    assert [descent]==[keys[r["class"]] for r in ledger if r["stage"]==9]
    print("Lean catalogue, 117 witnesses, descent key, 16 residual keys match the source-derived ledger")

def main(folder):
    for name in FILES:
        raw=fetch("prime-support/"+name+".py")
        (folder/(name+".py")).write_bytes(raw)
        imports=[m.module for m in ast.walk(ast.parse(raw)) if isinstance(m,ast.ImportFrom)]
        plain=[a.name for m in ast.walk(ast.parse(raw)) if isinstance(m,ast.Import) for a in m.names]
        assert set(plain)<={"unittest"}
        assert set(imports)<=set(FILES)|{"__future__","collections","dataclasses","fractions","functools","itertools","math"}
        print(sha256(raw).hexdigest(), name, "imports", sorted(set(imports)))
    sys.path.insert(0,str(folder))
    import three_block_p2qr_signatures as sig
    import p2qr_monomial_filter as f
    table=fetch("coupled-p2qr-scan/class_table.h")
    entries=re.findall(r'\{"(I[02]:[^"]+)", "([CEF]{3})", (true|false), (\{\{[^\n]+?\}\})\}',table.decode())
    assert len(entries)==134 and len(set(a for a,_,_,_ in entries))==134
    expected={a:(role, flag=="true", json.loads(arr.replace("{","[").replace("}","]"))) for a,role,flag,arr in entries}
    print(sha256(table).hexdigest(),"coupled-p2qr-scan/class_table.h")
    for path in ("prime-support/three-block-p2qr.md","prime-support/three-block-squarefree.md",
                 "prime-support/block-balance.md","prime-support/hourglass-sunit.md","coupled-p2qr-scan/gen_class_table.py"):
        print(sha256(fetch(path)).hexdigest(),path)
    census=sig.classify_all()
    labels={a for p in census for a in p.canonical_forms}
    assert labels==set(expected)
    print("Census: patterns",len(census),"assignments",sum(p.surviving_assignments for p in census),"matrices",len(labels))
    if "--upstream" in sys.argv or "--switches" in sys.argv:
        import unittest
        suite=unittest.defaultTestLoader.loadTestsFromNames(FILES[-2:-1] if "--switches" in sys.argv else FILES[-2:])
        if not unittest.TextTestRunner(verbosity=2).run(suite).wasSuccessful():
            raise SystemExit(1)
        return
    base=lambda pat,a: tuple((n,v,(c,0,0,0,0,0)) for n,v,c in f.inequalities(pat,a))
    stages=[base,f.exact_inequalities,f.full_inequalities,f.complete_inequalities,
            f.generalized_inequalities,f.sharp_axis_inequalities,f.sharp_skew_inequalities,f.sharp_skew_inequalities]
    ledger=[]
    for p in census:
        for form in p.canonical_forms:
            role,flag,matrix=expected[form]
            assert matrix==f.local_indices(p.pattern,form)
            row={"class":form,"role":role,"matrix":matrix,"stage":0}
            for stage,method in enumerate(stages,1):
                floors=f.prime_lower_bounds(p.pattern,form) if stage==len(stages) else FLOORS
                cert=ray_witness(method(p.pattern,form),floors)
                if cert:
                    row.update(stage=stage,certificate=cert)
                    break
            if row["stage"]==0 and role=="EEE":
                ev={(a.divisor_row,a.remaining_row,a.omitted_column) for a in f.generalized_comparisons(p.pattern,form)
                    if a.family=="A" and a.level==8}
                if ev=={(1,0,3),(2,0,2)}:
                    assert form=="I2:0000/01*0/011*"
                    row.update(stage=9,events=sorted(ev))
            assert flag==(row["stage"]>0), form
            ledger.append(row)
    counts=Counter(r["stage"] for r in ledger)
    assert [counts[i] for i in range(10)]==[16,58,27,10,9,6,3,3,1,1]
    print("stage counts",dict(sorted(counts.items())))
    print("independent integer-cone contradictions",sum(counts[i] for i in range(1,9)))
    print("complementary-axis descent",next(r["class"] for r in ledger if r["stage"]==9))
    print("residual",*[r["class"] for r in ledger if not r["stage"]])
    check_lean_data(ledger)
    for row in ledger:
        print("ROW",json.dumps(row,sort_keys=True,separators=(",",":")))

if __name__=="__main__":
    with tempfile.TemporaryDirectory() as work:
        main(Path(work))
