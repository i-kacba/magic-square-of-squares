"""Bitangents in good finite fibers and evaluation on known rational divisors."""
from itertools import product

from sympy import Poly, groebner, primerange, symbols

X,Y,Z = symbols("X Y Z")
F = (5*Y*Z**3+(4*Y**2+2*X*Y-7*X**2)*Z**2+
     (-9*Y**3+10*X*Y**2+4*X**2*Y-6*X**3)*Z+3*X**2*Y**2+2*X**3*Y)
terms=Poly(F,X,Y,Z).terms()
partials=[F.diff(v) for v in (X,Y,Z)]
points=[(0,0,1),(0,1,0),(0,1,1),(0,5,-9),(1,-1,1),(1,0,0),(1,1,-1),
        (3,-2,0),(3,-1,-3),(7,0,-6),(9,29,-45),(15,5,3),(21,-31,-49)]

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def normalize(a,p):
    k=next((x for x in a if x%p),0)
    return tuple(x*pow(k,-1,p)%p for x in a) if k else tuple(0 for _ in a)
def projective(p):
    for j in range(3):
        for v in product(range(p),repeat=2-j):
            yield (0,)*j+(1,)+v

def good(p):
    return all(list(groebner([g.subs(v,1) for g in [F]+partials],
                             *(u for u in (X,Y,Z) if u!=v),modulus=p))==[1]
               for v in (X,Y,Z))

def binary_square(q,p):
    a,b,c=q
    return normalize((a*a,2*a*b,2*a*c+b*b,2*b*c,c*c),p)
def multiply(f,g,p):
    out=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            out[i+j]=(out[i+j]+a*b)%p
    return out
def restricted(line,p):
    j=next(i for i,t in enumerate(line) if t)
    a,b=(i for i in range(3) if i!=j)
    forms=[None]*3
    forms[a]=[1,0]
    forms[b]=[0,1]
    forms[j]=[-line[a],-line[b]]
    powers=[[[1]] for _ in forms]
    for f,arr in zip(forms,powers):
        for _ in range(4):
            arr.append(multiply(arr[-1],f,p))
    v=[0]*5
    for (i,j,k),c in terms:
        n=multiply(multiply(powers[0][i],powers[1][j],p),powers[2][k],p)
        for i,k in enumerate(n):
            v[i]=(v[i]+int(c)*k)%p
    return normalize(v,p)
def bitangents(p):
    squares={binary_square(q,p) for q in projective(p)}
    return [l for l in projective(p) if restricted(l,p) in squares]

# For any chosen base point, retain rows defined at the entire fixed subset.
# If some contacts interfere at one prime, this subset still works at others.
from itertools import combinations
subsets=list(combinations(range(len(points)),4))
seen={s:{} for s in subsets}
for p in primerange(7,84):
    if not good(p):
        continue
    bt=bitangents(p)
    print("bitangent lines",p,len(bt),bt,flush=True)
    for s in subsets:
        P=[points[i] for i in s]
        rows=seen[s]
        eligible=[l for l in bt if all(dot(l,Q)%p for Q in P)]
        if len(eligible)<2:
            continue
        base=eligible[0]
        for line in eligible[1:]:
            b0=dot(base,P[0])%p
            a0=dot(line,P[0])%p
            values=[(dot(line,Q)*b0*pow(dot(base,Q)*a0,-1,p))%p for Q in P[1:]]
            bits=[int(pow(v,(p-1)//2,p)!=1) for v in values]
            row=sum(v<<i for i,v in enumerate(bits))
            if row:
                rows.setdefault(row,(p,base,line,bits,values))
        for a,b,c in combinations(rows,3):
            if a^b^c:
                print("independent local characters",P,[rows[r] for r in (a,b,c)],flush=True)
                raise SystemExit(0)
print("three independent characters not found",flush=True)

