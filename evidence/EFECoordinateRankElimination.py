"""Saturated bitangent algebra of the A(+++) plane quartic."""
import subprocess
import warnings
from itertools import combinations

from sympy.utilities.exceptions import SymPyDeprecationWarning
warnings.filterwarnings('ignore', category=SymPyDeprecationWarning)

from sympy import Poly, QQ, factor_list, groebner, primerange, symbols

X,Y,Z,s,t = symbols("X Y Z s t")
F = (5*Y*Z**3+(4*Y**2+2*X*Y-7*X**2)*Z**2+
     (-9*Y**3+10*X*Y**2+4*X**2*Y-6*X**3)*Z+3*X**2*Y**2+2*X**3*Y)
R = Poly(F.subs(X,s*Y+t*Z).subs(Z,1),Y)
def sing(expr):
    return str(expr).replace("**","^")
a,b,c,d,e = list(map(sing,R.all_coeffs()))
def compute(p):
    prompt=f"""
ring D={p},(L,s,t),dp;
poly a={a};
poly b={b};
poly c={c};
poly d={d};
poly e={e};
poly m=4*a*c-b^2;
ideal J=8*a^2*d-b*m,64*a^3*e-m^2,L*a-1;
option(redSB);
ideal M=std(J);
print(vdim(M));
ring K={p},(L,s,t),lp;
ideal N=fglm(D,M);
print(size(N));
short=0;
for(int idx=1;idx<=size(N);idx++){{print(string(N[idx]));}}
quit;
"""
    out=subprocess.run(["Singular","-q"],input=prompt,text=True,
                       stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=35,check=True)
    lines=out.stdout.splitlines()
    assert lines[:2]==["28","3"],out.stdout
    def compact_power(line):
        import re
        return re.sub(r"([Lst])([0-9]+)",r"\1**\2",line).replace("^","**")
    polynomials=[Poly(compact_power(line),*symbols("L s t"),domain=QQ) for line in lines[2:]]
    return polynomials


L=symbols("L")
polynomials=compute(0)
f=Poly(next(q.as_expr() for q in polynomials if q.degree(L)==q.degree(s)==0),t,domain=QQ)
assert f.degree()==28 and f.gcd(f.diff()).degree()==0 and f.is_irreducible
recover=next(q for q in polynomials if q.degree(s)==1)
scale=recover.coeff_monomial(s)
assert scale
g=Poly(-recover.as_expr().subs(s,0)/scale,t,domain=QQ)
assert g.degree()==27
print("rational bitangent algebra: degree",f.degree(),"irreducible",flush=True)
print("eliminant",f.as_expr(),flush=True)
print("s(t) coefficients in ascending order",list(reversed(g.all_coeffs())),flush=True)

coeffs=R.all_coeffs()
partials=[F.diff(v) for v in (X,Y,Z)]

def good(p):
    return all(list(groebner([g.subs(v,1) for g in [F]+partials],
                             *(u for u in (X,Y,Z) if u!=v),modulus=p))==[1]
               for v in (X,Y,Z))

def modulo(f,p):
    return Poly.from_list([int(c.p)*pow(int(c.q),-1,p)%p for c in f.all_coeffs()],
                          t,modulus=p)

def bitangent_data(p):
    try:
        ff,gg=modulo(f,p),modulo(g,p)
    except ValueError:
        return None
    if ff.degree()!=28 or ff.gcd(ff.diff()).degree()!=0 or not good(p):
        return None
    ff=ff.monic()
    inp=Poly(t,t,modulus=p)
    const=lambda c: Poly(c,t,modulus=p)
    def substitute(h):
        acc=const(0)
        for (i,j),k in Poly(h,s,t).terms():
            acc=(acc+const(k)*gg**i*inp**j).rem(ff)
        return acc
    aa,bb,cc,dd,ee=map(substitute,coeffs)
    m=4*aa*cc-bb**2
    if aa.gcd(ff).degree()!=0:
        print('chart degenerates at',p,flush=True)
        return None
    assert (8*aa**2*dd-bb*m).rem(ff).is_zero
    assert (64*aa**3*ee-m*m).rem(ff).is_zero
    factors=[h for h,m in factor_list(ff)[1]]
    return gg,factors

points=[(0,0,1),(0,1,0),(0,1,1),(0,5,-9),(1,-1,1),(1,0,0),(1,1,-1),
        (3,-2,0),(3,-1,-3),(7,0,-6),(9,29,-45),(15,5,3),(21,-31,-49)]
subsets=list(combinations(range(len(points)),4))
seen={subset:{} for subset in subsets}
seven_cycle=False
for p in primerange(7,152):
    datum=bitangent_data(p)
    if datum is None:
        continue
    gg,ff=datum
    degrees=[h.degree() for h in ff]
    print("verified complete bitangent fiber",p,degrees,flush=True)
    if any(n%7==0 for n in degrees) and not seven_cycle:
        print("first Frobenius order divisible by seven",p,flush=True)
        seven_cycle=True
    if p==7:
        assert degrees==[1,9,9,9]
    if p==13:
        assert degrees==[3,5,5,15]
    V=[[int(h.resultant(Poly(X0-Y0*gg.as_expr()-Z0*t,t,modulus=p)))%p
         for X0,Y0,Z0 in points] for h in ff]
    odd=[j for j,n in enumerate(degrees) if n%2==1]
    even=[(j,) for j,n in enumerate(degrees) if n%2==0]+list(combinations(odd,2))
    for ids in even:
        if len(ids)==1:
            vals=V[ids[0]]
        else:
            vals=[x*y%p for x,y in zip(V[ids[0]],V[ids[1]])]
        for subset in subsets:
            if not all(vals[j] for j in subset):
                continue
            vv=[vals[j]*pow(vals[subset[0]],-1,p)%p for j in subset[1:]]
            bits=[int(pow(v,(p-1)//2,p)!=1) for v in vv]
            row=sum(v<<i for i,v in enumerate(bits))
            rows=seen[subset]
            if row:
                rows.setdefault(row,(p,ids,bits,vv))
            for a,b,c in combinations(rows,3):
                if a^b^c:
                    print("independent local characters from bitangent orbits",
                        [points[j] for j in subset],[rows[r] for r in (a,b,c)],flush=True)
                    raise SystemExit(0)

print("three independent orbit characters not found",flush=True)

