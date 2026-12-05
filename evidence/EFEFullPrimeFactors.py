"""Factor the exact torus determinants of the A and C EFE frames."""
from itertools import product
from sympy import symbols, expand, factor_list, Poly
x,y=symbols('x y')
def invol(h):
    return h.xreplace({x:1/x,y:1/y})
models={'A':[1/(x**2*y),y/x**2,x,x**2*y],
        'C':[1/(x**2*y),x**2*y,1/x,x**2/y]}
for name,(a,b,c,d) in models.items():
    for s,t,v in product((1,-1),repeat=3):
        F=a+s*b-t*c
        G=a-s*b-v*d
        det=Poly(expand(x**4*y**2*(invol(F)*G-F*invol(G))),x,y)
        factors=factor_list(det.as_expr())
        print(name,(s,t,v),factors,flush=True)

