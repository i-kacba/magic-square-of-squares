"""Exact chart certificates bounding the bad primes for the plane quartic."""
import subprocess

from sympy import Poly, denom, factorint, ilcm, symbols

X,Y,Z,x,y=symbols("X Y Z x y")
F=(5*Y*Z**3+(4*Y**2+2*X*Y-7*X**2)*Z**2+
   (-9*Y**3+10*X*Y**2+4*X**2*Y-6*X**3)*Z+3*X**2*Y**2+2*X**3*Y)
forms=[F]+[F.diff(v) for v in (X,Y,Z)]
def chart(e):
    v=[v for v in (X,Y,Z) if v!=e]
    return [Poly(f.subs(e,1).subs(dict(zip(v,[x,y]))),x,y).as_expr() for f in forms]
def sing(f):
    return str(f).replace("**","^")
def script(prompt):
    out=subprocess.run(["Singular","-q"],input=prompt,text=True,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=12,check=True)
    return out.stdout.strip().splitlines()
def lift(e):
    polynomials=chart(e)
    items=",".join(map(sing,polynomials))
    data=script(f"""
ring R=0,(x,y),dp;
ideal I={items};
matrix D=lift(I,ideal(1));
short=0;
for(int j=1;j<=4;j++){{print(string(D[j,1]));}}
quit;
""")
    assert len(data)==4,data
    vals=[Poly(z.replace("^","**"),x,y) for z in data]
    assert sum((u*Poly(v,x,y) for u,v in zip(vals,polynomials)),Poly(0,x,y)).as_expr()==1
    den=ilcm(*[denom(c) for u in vals for c in u.coeffs()])
    print("Bezout denominator for chart",e,int(den),"degree",list(map(lambda x:x.total_degree(),vals)),flush=True)
    return den
candidates={2,3}
for e in (X,Y,Z):
    candidates.update(factorint(lift(e)))
for p in sorted(candidates):
    bad=[]
    for e in (X,Y,Z):
        S=",".join(map(sing,chart(e)))
        v=script(f"""
ring R={p},(x,y),dp;
ideal I={S};
ideal B=std(I);
short=0;
print(size(B));
if(size(B)==1){{print(string(B[1]));}}
quit;
""")
        if v!=["1","1"]:
            bad.append(str(e))
    print("candidate",p,"bad charts",bad,flush=True)

