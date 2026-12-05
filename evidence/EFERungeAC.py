"""Find integral torus functions for A/C by two independent Laurent divisions."""
from itertools import product
from functools import reduce
from math import gcd, lcm
import argparse

from sympy import Matrix, Poly, QQ, expand, factor_list, symbols

x,y=symbols('x y')
def model(kind, s,t,v):
    top=x**4*y**2
    if kind=='A':
        S,T=1+s*y**2-t*x**3*y,1-s*y**2-v*top
        Sr,Tr=top+s*x**4-t*x*y,top-s*x**4-v
    else:
        S,T=1+s*top-t*x*y,1-s*top-v*x**4
        Sr,Tr=top+s-t*x**3*y,top-s-v*y**2
    fs=factor_list(expand(Sr*T-S*Tr))[1]
    [F]=[Poly(f,x,y) for f,k in fs if f not in (x*y+1,x*y-1) and k==1]
    return F

def flipped(F, invert_y):
    return Poly.from_dict({(i,F.degree(y)-j if invert_y else j):c
                           for (i,j),c in F.terms()},gens=(x,y))

def constraints(F, degrees, idx, basis, strict):
    # Quotient of formal series H/F at infinity of coordinate idx.
    # Polynomial part at powers >=1-degree(F) must have Laurent coefficients.
    coef_var=(y,x)[idx]
    coef=lambda d: Poly.from_dict({(t[1-idx],):c for t,c in F.terms() if t[idx]==d},
                                  gens=(coef_var,),domain=QQ)
    n=F.degree((x,y)[idx])
    head=coef(n)
    core=head.exquo(Poly(coef_var**min(i for (i,),_ in head.terms()),coef_var,domain=QQ))
    if core.degree()==0:
        return []
    power=degrees[idx]+int(strict)
    one=Poly(1,coef_var,domain=QQ)
    u=Poly(coef_var,coef_var,domain=QQ)
    head_pows=[head**k for k in range(power+1)]
    rec=[one]
    for k in range(1,power):
        rec.append(-sum((coef(n-j)*rec[k-j]*head_pows[j-1]
                         for j in range(1,min(n,k)+1)),0*one))
    rows=[]
    for level in range(power):
        modulus=core**(level+1)
        cols=[]
        for t in basis:
            i,j=t[idx],t[1-idx]
            skip=degrees[idx]-i
            value=(u**j*rec[level-skip]*head_pows[skip]).rem(modulus) if skip<=level else 0*one
            cols.append(value)
        for k in range(modulus.degree()):
            row=[c.nth(k) for c in cols]
            if any(row):
                rows.append(row)
    return rows

def seek(F, strict=False):
    for limit in (3,4,5,6,7,8,9,10,12):
        degrees=(limit,limit)
        # Excluding the leading lexicographic monomial of F removes all
        # representatives of multiples of the equation, including constants.
        lead=F.terms()[0][0]
        start=int(strict)
        basis=[(i,j) for i in range(start,limit+1) for j in range(start,limit+1)
               if (i,j)!=(0,0) and not (i>=lead[0] and j>=lead[1])]
        rows=sum((constraints(F,degrees,k,basis,strict) for k in (0,1)),[])
        M=Matrix(rows) if rows else Matrix.zeros(0,len(basis))
        ker=M.to_DM().nullspace().to_Matrix()
        if ker.rows:
            ans=[]
            prim=[]
            for row in ker.tolist():
                scale=lcm(*(int(v.q) for v in row))
                ints=[int(v*scale) for v in row]
                g=reduce(gcd,ints)
                prim.append([v//g for v in ints])
            for row in Matrix(prim).lll().tolist():
                scale=lcm(*(int(v.q) for v in row))
                ints=[int(v*scale) for v in row]
                g=reduce(gcd,ints)
                coeff=[i//g for i in ints]
                H=Poly.from_dict({t:v for t,v in zip(basis,coeff) if v},gens=(x,y))
                ans.append((sum(map(abs,coeff)),H))
            return min(ans,key=lambda p:p[0])
    return None

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('--strict',action='store_true')
    strict=parser.parse_args().strict
    for kind,sign in [('A',(1,1,1)),('A',(1,1,-1)),('C',(-1,1,1)),('C',(-1,-1,-1))]:
        for inv in (True,False):
            F=flipped(model(kind,*sign),inv)
            # If the infinity-infinity corner is absent, skip that chart.
            if F.coeff_monomial(x**F.degree(x)*y**F.degree(y)):
                continue
            res=seek(F,strict)
            print(kind,sign,'invert_y',inv,'function',res,flush=True)
