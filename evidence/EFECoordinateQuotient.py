"""Exact local checks and a bounded rational-point scan of the A(+++) quotient."""
from itertools import product
from fractions import Fraction
from math import gcd, isqrt
from sympy import Poly, QQ, factor_list, groebner, resultant, symbols

X,Y,Z,T = symbols("X Y Z T")
quartic = (5*Y*Z**3+(4*Y**2+2*X*Y-7*X**2)*Z**2+
           (-9*Y**3+10*X*Y**2+4*X**2*Y-6*X**3)*Z+3*X**2*Y**2+2*X**3*Y)
derivatives = [quartic.diff(v) for v in (X,Y,Z)]

def smooth_mod(p):
    for coordinate in (X,Y,Z):
        others = [v for v in (X,Y,Z) if v != coordinate]
        basis = groebner([f.subs(coordinate,1) for f in [quartic]+derivatives],
                         *others, modulus=p)
        if list(basis) != [1]:
            return False
    return True

def count(p, polynomial):
    # Coefficients in a polynomial basis, low degree first.
    d = len(polynomial)
    elems = list(product(range(p), repeat=d))
    zero,one = elems[0],(1,)+(0,)*(d-1)
    def add(a,b):
        return tuple((x+y)%p for x,y in zip(a,b))
    def scale(a,n):
        return tuple(x*n%p for x in a)
    def mul(a,b):
        v = [0]*(2*d-1)
        for i in range(d):
            for j in range(d):
                v[i+j] += a[i]*b[j]
        for j in range(2*d-2,d-1,-1):
            for k,c in enumerate(polynomial):
                v[j-d+k] -= v[j]*c
        return tuple(x%p for x in v[:d])
    def power(a,n):
        r=one
        for _ in range(n):
            r=mul(r,a)
        return r
    terms=Poly(quartic,X,Y,Z).terms()
    def test(x,y,z):
        out=zero
        for (i,j,k),n in terms:
            out=add(out,scale(mul(mul(power(x,i),power(y,j)),power(z,k)),int(n)))
        return out==zero
    return (sum(test(one,y,z) for y in elems for z in elems)
            +sum(test(zero,one,z) for z in elems)+int(test(zero,zero,one)))

for p in (3,5,7,11,13,17,19):
    print("smooth",p,smooth_mod(p),flush=True)
    if p>7 or not smooth_mod(p):
        continue
    choices=[]
    for degree in (1,2,3):
        for c in product(range(p),repeat=degree):
            f=Poly(T**degree+sum(a*T**i for i,a in enumerate(c)),T,modulus=p)
            if f.is_irreducible:
                choices.append(c)
                break
    Ns=[count(p,c) for c in choices]
    s1,s2,s3=[p**i+1-n for i,n in enumerate(Ns,1)]
    a1=-s1
    a2=-(s2+a1*s1)//2
    a3=-(s3+a1*s2+a2*s1)//3
    F=Poly(T**6+a1*T**5+a2*T**4+a3*T**3+p*a2*T**2+p**2*a1*T+p**3,T,domain=QQ)
    assert Ns == [10,78,319]
    assert Poly(F,T,modulus=2).is_irreducible
    print("counts",Ns,"models",choices,"Frobenius",F.as_expr(),
          "irreducible modulo 2",flush=True)
    ratios = Poly(resultant(F.as_expr(), F.as_expr().subs(T,X*T), T), X, domain=QQ)
    off_diagonal = ratios.exquo(Poly((X-1)**6,X,domain=QQ))
    _, factors = factor_list(off_diagonal)
    assert sorted((f.degree(), multiplicity, f.primitive()[1].LC()) for f,multiplicity in factors) == [
        (6,1,49),(12,2,343)
    ]
    print("nontrivial Frobenius ratio factors",factors,flush=True)

def eval_int(x,y,z):
    return (5*y*z**3+(4*y*y+2*x*y-7*x*x)*z*z+
            (-9*y**3+10*x*y*y+4*x*x*y-6*x**3)*z+3*x*x*y*y+2*x**3*y)
cap=100
points=set()
for x in range(cap+1):
    for y in range(-cap,cap+1):
        for z in range(-cap,cap+1):
            if not (x>0 or y>0 or (y==0 and z>0)):
                continue
            if gcd(gcd(x,y),z)==1 and eval_int(x,y,z)==0:
                points.add((x,y,z))
print("bounded primitive projective points",cap,sorted(points),flush=True)

def square(q):
    return q >= 0 and isqrt(q.numerator)**2 == q.numerator and isqrt(q.denominator)**2 == q.denominator

off_axes = {(x,y,z): Fraction(z,y) for x,y,z in points if x*y*z}
print("off-axis lift square classes",sorted(off_axes.items()),flush=True)
assert all(not square(h) for h in off_axes.values())

