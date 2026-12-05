"""Specialize Flynn's Appendix A and C and obtain rational ideal membership witnesses.
Generated identities are checked independently by Lean.
"""
import ast
import json
import operator
import re
import subprocess
from pathlib import Path
from urllib.request import urlopen

import sympy as sp

root = "https://people.maths.ox.ac.uk/flynn/genus2/kummer/"
names = dict(zip(("k1", "k2", "k3", "k4"), sp.symbols("i j k v")))
variables = tuple(names.values())
F, B, D = map(sp.Integer, (4620, -9651, 5040))
names.update({f"f{i}": c for i, c in enumerate((0, D/F, 0, B/F, 0, 1, 0))})

def parse(node):
    if isinstance(node, ast.Name):
        return names[node.id]
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return sp.Integer(node.value)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        return (-1 if isinstance(node.op, ast.USub) else 1) * parse(node.operand)
    if isinstance(node, ast.BinOp):
        op = {ast.Add: operator.add, ast.Sub: operator.sub,
              ast.Mult: operator.mul, ast.Pow: operator.pow}[type(node.op)]
        return op(parse(node.left), parse(node.right))
    raise ValueError(ast.dump(node))

def read_forms(file, keys):
    with urlopen(root + file, timeout=30) as response:
        source = re.sub(r"#[^\n]*", "", response.read().decode())
    for name in keys:
        match = re.search(r"\b" + name + r"\s*:=([^:;]+)[:;]", source)
        expr = "".join(match.group(1).split()).replace("^", "**")
        names[name] = sp.expand(parse(ast.parse(expr, mode="eval").body))

def fmt(expr):
    if not expr.free_symbols:
        return str(expr)
    poly = sp.Poly(expr, *sorted(expr.free_symbols, key=str))
    result = []
    for exp, c in poly.terms():
        factors = [f"({c})"]
        factors += [f"{v}^{n}" for v,n in zip(poly.gens, exp) if n]
        result.append("*".join(factors))
    return "+".join(result)

def terms(poly):
    return [(list(powers),str(c)) for powers, c in sp.Poly(poly,*variables).terms()]

def lift(gens, targets, vars_, raw=False):
    data = ["ring r=0,(" + ",".join(vars_) + "),dp;", "short=0;",
            "ideal I=" + ",".join(map(fmt, gens)) + ";",
            "ideal J=" + ",".join(map(fmt, targets)) + ";",
            "matrix M=lift(I,J);", 'if(matrix(I)*M!=matrix(J)){ERROR("invalid ideal membership");}',
            'int i,j;for(i=1;i<=nrows(M);i++){for(j=1;j<=ncols(M);j++){print("ENTRY "+string(i)+" "+string(j)+" "+string(M[i,j]));}}',
            "quit;"]
    out = subprocess.run(["Singular", "-q"], input="\n".join(data), text=True, capture_output=True, check=True)
    lines = out.stdout.splitlines()
    if any("?" in line or "error" in line.lower() for line in lines):
        raise RuntimeError(out.stdout[:2500] + out.stderr)
    results = {}
    for line in lines:
        if line.startswith("ENTRY "):
            _, i,j,p = line.split(" ", 3)
            results[int(i)-1,int(j)-1] = p if raw else sp.sympify(p.replace("^","**"), locals={str(v):v for v in variables})
    assert len(results) == len(gens)*len(targets)
    return results

read_forms("duplication", ("delta1","delta2","delta3","delta4"))
read_forms("defining.equations", ("R","S","T","kummeqn"))
forms = [names[f"delta{i}"] for i in range(1,5)] + [names["kummeqn"]]
den = sp.ilcm(*[c.q for p in forms[:4] for c in sp.Poly(p,*variables).coeffs()])
sden = sp.ilcm(*[c.q for c in sp.Poly(forms[4],*variables).coeffs()])
int_forms = [sp.expand(den*f) for f in forms[:4]] + [sp.expand(sden*forms[4])]
coeffs = lift(int_forms, [v**8 for v in variables], list(map(str,variables)))
columns = []
for j in range(4):
    polys = [coeffs[i,j] for i in range(5)]
    n = sp.ilcm(*[c.q for p in polys for c in sp.Poly(p,*variables).coeffs()])
    columns.append((str(n), [terms(sp.expand(n*p)) for p in polys]))
s,p,a,b = sp.symbols("s p a b")
r0 = -p*(F*(s**3-2*s*p)+B*s)
r1 = F*(s**4-3*s**2*p+p**2)+B*(s**2-p)+D
rels = [r0-a**2+p*b**2, r1-2*a*b-s*b**2]
q0, q1 = F*(s**3-4*s*p)+B*s-b**2, F*(3*s**2-2*p)+B
E = 2*(a**2+s*a*b+p*b**2)
T = a*q1-b*q0
L = (a+s*b)*q0+p*b*q1
J = (q0**2+s*q0*q1+p*q1**2)/2+s*F*E-b*T
fourth = b**2/F-(B/F)*s-s**3+s*p
raw = [T**2/F**3,(F*E**2-2*T*L)/F**3,
       (L**2+2*b*T*E-2*F*s*E**2)/F**3,
       (J**2+F*(-6*s*L**2+2*L*b*E+F*(2*p-B/F)*E**2-6*L*p*T+2*(B/F)*L*T))/F**4]
vals = [f.subs(dict(zip(variables, (1,s,p,fourth)))) for f in int_forms]
targets = [sp.expand(val-4*den*expect) for val,expect in zip(vals[:4],raw)] + [sp.expand(vals[4])]
ids = lift(rels, targets, ["a","b","s","p"], raw=True)
output = {"forms":[fmt(p) for p in int_forms], "terms":[terms(p) for p in int_forms],
          "factor":str(den), "columns":columns,
          "relations":[[ids[i,j] for i in range(2)] for j in range(5)]}
Path("logs/Edge01MordellWeilQuartics.json").write_text(json.dumps(output,indent=1)+"\n")
print("Checked four eighth-power identities and all five quadratic-chart identities.")
