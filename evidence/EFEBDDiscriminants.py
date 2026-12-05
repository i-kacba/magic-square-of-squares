"""Compute the B and D Laurent determinants and discriminants in the second phase."""
from itertools import product
from sympy import Poly, QQ, factor_list, expand, symbols, discriminant
x,y=symbols('x y')
def invol(f):
    return f.xreplace({x:1/x,y:1/y})
models={'B':[1/(x**2*y),y/x**2,x*y,x**2],
        'D':[1/(x**2*y),x**2/y,1/x,x**2*y]}
for name,(a,b,c,d) in models.items():
    for s,t,v in product((1,-1),repeat=3):
        F=a+s*b-t*c
        G=a-s*b-v*d
        norm=Poly(expand(x**4*y**2*(invol(F)*G-F*invol(G))),x,y)
        factors=factor_list(norm.as_expr())[1]
        print(name,(s,t,v),'factors',[(Poly(f,x,y).degree_list(),m) for f,m in factors],flush=True)
        for f,m in factors:
            if x not in f.free_symbols or y not in f.free_symbols: continue
            P=Poly(f,y)
            disc=Poly(discriminant(f,y),x)
            print(' y=',P.degree(),'lp=',P.LC(),'const=',P.TC(),'disc=',[(Poly(g,x).degree(),k, str(g) if Poly(g,x).degree()<=2 else '***') for g,k in factor_list(disc.as_expr())[1]],flush=True)
            print(' F=',f,flush=True)

