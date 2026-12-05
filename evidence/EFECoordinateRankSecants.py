"""Exact secant and tangent generation from known A(+++) quotient points."""
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm

from sympy import Matrix, Poly, QQ, factor_list, groebner, symbols

X, Y, Z, T = symbols("X Y Z T")
F = (5*Y*Z**3+(4*Y**2+2*X*Y-7*X**2)*Z**2+
     (-9*Y**3+10*X*Y**2+4*X**2*Y-6*X**3)*Z+3*X**2*Y**2+2*X**3*Y)
fd = [F.diff(v) for v in (X,Y,Z)]

def evaluate(f, p):
    return sum(int(c)*p[0]**i*p[1]**j*p[2]**k for (i,j,k), c in f)

terms = Poly(F,X,Y,Z).terms()
gradient = [Poly(f,X,Y,Z).terms() for f in fd]

def primitive(p):
    p = tuple(Fraction(t) for t in p)
    den = lcm(*(x.denominator for x in p))
    q = tuple(int(x*den) for x in p)
    common = gcd(*q)
    q = tuple(x//common for x in q)
    return q if next(x for x in q if x) > 0 else tuple(-x for x in q)

def cross(p,q):
    return (p[1]*q[2]-p[2]*q[1],p[2]*q[0]-p[0]*q[2],p[0]*q[1]-p[1]*q[0])

axes = [(1,0,0),(0,1,0),(0,0,1)]

def tangent(p):
    coeff = tuple(evaluate(g,p) for g in gradient)
    v = next(v for axis in axes if any(v := cross(coeff,axis)) and any(cross(p,v)))
    return p,v

def rational_section(p,q):
    r = Poly(sum(int(c)*(p[0]+q[0]*T)**i*(p[1]+q[1]*T)**j*(p[2]+q[2]*T)**n
                 for (i,j,n),c in terms),T,domain=QQ)
    sections = {primitive(tuple(a+b*Fraction(-f.nth(0)/f.nth(1)) for a,b in zip(p,q))): m
                for f,m in factor_list(r)[1] if f.degree()==1}
    if r.degree() < 4:
        sections[primitive(q)] = 4-r.degree()
    return sections

seed = {(0,0,1),(0,1,0),(0,1,1),(0,5,-9),(1,-1,1),(1,0,0),(1,1,-1),
        (3,-2,0),(3,-1,-3),(7,0,-6),(9,29,-45),(15,5,3),(21,-31,-49)}
assert all(evaluate(terms,p)==0 for p in seed)
def red(p,l):
    c=pow(next(x%l for x in p if x%l),-1,l)
    return tuple(c*x%l for x in p)
def smooth(p):
    return all(list(groebner([g.subs(v,1) for g in [F]+fd],
                             *(u for u in (X,Y,Z) if u!=v),modulus=p))==[1]
               for v in (X,Y,Z))
def collision_classes(points,l):
    field = {}
    for p in points:
        field.setdefault(red(p,l),[]).append(p)
    return {r:sorted(pp) for r,pp in field.items() if len(pp)>1}

def rank_three_witness(points,primes):
    for p in primes:
        collisions=collision_classes(points,p)
        required=sum(len(c)-1 for c in collisions.values())
        if required>4 and smooth(p):
            print("excess certificate",p,collisions,flush=True)
            return True
        for a,b,c in combinations(collisions,3):
            if sum(v*w for v,w in zip(a,cross(b,c)))%p and smooth(p):
                print("noncollinear certificate",p,{k:collisions[k] for k in (a,b,c)},flush=True)
                return True
        # A vanishing order >=2 forces the tangent line in the canonical model.
        for r,pp in collisions.items():
            if len(pp)>2:
                line=tuple(evaluate(g,r)%p for g in gradient)
                for s in collisions:
                    if sum(a*b for a,b in zip(line,s))%p and smooth(p):
                        print("tangent certificate",p,{k:collisions[k] for k in (r,s)},flush=True)
                        return True
    return False

primes=(7,11,13,17,19,23,29,31,37,41,43,47)
points=set(seed)
for i in range(3):
    new=set()
    lines={}
    for p,q in list(combinations(sorted(points),2))+[tangent(p) for p in sorted(points)]:
        line=primitive(cross(p,q))
        if line not in lines:
            lines[line]=p,q
    intersections = [rational_section(p,q) for p,q in lines.values()]
    for section in intersections:
        new.update(section)
    assert all(evaluate(terms,p)==0 for p in new)
    new-=points
    points.update(new)
    print("secant/tangent round",i+1,"new",len(new),sorted(new),flush=True)
    if rank_three_witness(points,primes) or not new:
        break
print("mod seven collision classes",collision_classes(points,7),flush=True)

ordered=sorted(seed)
complete=[list(section.get(p,0) for p in ordered) for section in intersections
          if sum(section.values())==4 and set(section)<=seed]
base=complete[0]
rows=[[a-b for a,b in zip(section,base)] for section in complete[1:]]
B=Matrix(rows)
print("complete rational line sections",len(complete),"relation rank",B.rank(),flush=True)
print("point order",ordered,flush=True)
print("line sections",complete,flush=True)

