"""Check both projective charts and binary-quartic discriminants of all B/D frames."""
from itertools import product
from sympy import Poly, discriminant, expand, factor, gcd, symbols
x,y=symbols('x y')
codes={'B':[(0,0),(0,2),(3,2),(4,1)],'D':[(0,0),(4,0),(1,1),(4,2)]}
def equation(code,s,t,v):
    a,b,c,d=[x**i*y**j for i,j in code]
    A,B,C,D=[x**(4-i)*y**(2-j) for i,j in code]
    return Poly((A+s*B-t*C)*(a-s*b-v*d)-(a+s*b-t*c)*(A-s*B-v*D),x,y)
def flip(P,i,j):
    return Poly(sum(k*x**(8-a if i else a)*y**(4-b if j else b) for (a,b),k in P.terms()),x,y)
for name, code in codes.items():
    for s,t,v in product((1,-1),repeat=3):
        F=equation(code,s,t,v)
        assert F.degree_list()==(8,4) and flip(F,True,True)==-F
        disc=Poly(discriminant(F.as_expr(),y),x)
        if name=='B':
            assert disc.degree()==48 and disc.nth(0)!=0
            branch=disc
        else:
            assert disc.degree()==46 and disc.nth(0)==disc.nth(1)==0 and disc.nth(2)!=0
            branch=disc.exquo(Poly(x**2,x))
            for G in (F,flip(F,True,True)):
                fiber=Poly(G.as_expr().subs(x,0),y)
                assert fiber.degree()==2 and fiber.nth(0)!=0
                assert gcd(fiber,fiber.diff()).degree()==0
                node=flip(G,False,True)
                cone=Poly(sum(k*x**a*y**b for (a,b),k in node.terms() if a+b==2),x,y)
                assert all(a+b>=2 for (a,b),_ in node.terms())
                assert cone.coeff_monomial(x*y)!=0 and cone.coeff_monomial(x**2)==0
        ell=next(l for l in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101) if
            (m:=Poly(branch.as_expr(),x,modulus=l)).degree()==branch.degree() and gcd(m,m.diff()).degree()==0)
        print(name,s,t,v,'disc_degree',disc.degree(),'squarefree_part',branch.degree(),'prime',ell,
              'fiber_at_zero',factor(F.as_expr().subs(x,0)), 'node_cone',factor(cone.as_expr()) if name=='D' else '-',flush=True)

