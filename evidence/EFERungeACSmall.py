"""Find small real- or imaginary-valued integral functions for the residual A/C curves."""
from math import gcd,lcm
from functools import reduce
from itertools import product
from sympy import Matrix, Poly
from EFERungeAC import constraints,model,x,y

def seek_sym(F, dx, dy, sign):
    # Shift the coefficient indices only in the passive Laurent variable.
    degrees=dx,dy
    pairs=[(i,j) for i in range(dx+1) for j in range(-dy,dy+1) if i or j>0]
    full=pairs+[(-i,-j) for i,j in pairs]
    rows=[]
    for idx in (0,1):
        col=[(i+(dx if idx==1 else 0),j+(dy if idx==0 else 0)) for i,j in full]
        rs=constraints(F,degrees,idx,col,False)
        rows.extend([[a+sign*b for a,b in zip(r[:len(pairs)],r[len(pairs):])] for r in rs])
    M=Matrix(rows) if rows else Matrix.zeros(0,len(pairs))
    ker=M.to_DM().nullspace().to_Matrix()
    if not ker.rows:
        return
    prim=[]
    for v in ker.tolist():
        a=lcm(*(int(k.q) for k in v))
        vals=[int(k*a) for k in v]
        g=reduce(gcd,vals)
        prim.append([v//g for v in vals])
    for v in Matrix(prim).lll().tolist():
        terms={k:s*c for j,c in zip(pairs,v) if c for k,s in [(j,1),((-j[0],-j[1]),sign)]}
        shifted=Poly.from_dict({(i+dx,j+dy):c for (i,j),c in terms.items()},gens=(x,y))
        # A nonzero remainder equivalent to a constant is discarded as well.
        rem=shifted.rem(F)
        cm=Poly(x**dx*y**dy,x,y).rem(F)
        if rem.is_zero or (cm and rem*cm.LC()==cm*rem.LC()):
            continue
        yield sum(abs(int(c)) for c in terms.values()),terms

if __name__=='__main__':
    for kind,ss in [('A',(1,1,1)),('A',(1,1,-1)),('C',(-1,1,1)),('C',(-1,-1,-1))]:
        F=model(kind,*ss)
        solutions=[]
        for d in [(2,1),(3,1),(4,1),(3,2),(4,2),(5,2),(5,3),(6,3)]:
            for sign in (1,-1):
                solutions.extend((b,H,sign) for b,H in seek_sym(F,*d,sign))
            if solutions:
                b,H,sign=min(solutions,key=lambda sol:sol[0])
                print(kind,ss,d,'bound',b,'symmetry',sign,sorted(H.items()),flush=True)
                break
