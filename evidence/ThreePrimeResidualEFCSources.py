"""Exact rational control for the two EFC curve models at Schwarz's pinned revision."""
import ast
import hashlib
from urllib.request import urlopen

import sympy as sp

REV = "d35c18fd28ed6606e3d0c26c833c2fc2f8c73491"
BASE = f"https://raw.githubusercontent.com/uwe-schwarz/magic-squares-of-squares/{REV}/research/"
NAME = "coupled-p2qr-scan/torus_curve.py"
SHA256 = "a227e86200f5e41c715ea2015e57162d333eace1cbd4f9fb342a60c69f4b2a8f"
with urlopen(BASE + NAME, timeout=30) as response:
    source = response.read()
assert hashlib.sha256(source).hexdigest() == SHA256
names = {"_cmul", "_unit_factor", "normalized_column_real_imag", "pattern_equations"}
tree = ast.parse(source)
tree.body = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name in names]
assert len(tree.body) == len(names)
slopes = (sp.Integer(1), sp.Integer(0), sp.Rational(1, 2))
env = dict(sp=sp, **dict(zip(("T1", "T2", "T3"), slopes)))
exec(compile(tree, NAME, "exec"), env)
rho = [(1 + sp.I*s)/(1 - sp.I*s) for s in slopes]

print(REV, SHA256, NAME)
for suffix, index, edge_sign in [("*001", -1, -1), ("*011", 1, 1)]:
    weights = [(-2,-2,-1,-2), (-1,1,-1,1), (0,-1,index,1)]
    values = [sp.im(sp.expand_complex(sp.prod(z**(2*w) for z,w in zip(rho, col))))
              for col in zip(*weights)]
    physical = (edge_sign*values[2] - values[0] - values[1], values[3] - values[0] + values[1])
    stored = env["pattern_equations"](weights, 1, edge_sign, 1, False)
    assert physical == (0, 0) and stored == (18, 0)
    print(suffix, "slopes", slopes, "imaginary parts", values, "physical", physical, "stored", stored)

