"""Exhaust the bounded integer values of the small A/C Runge functions."""

import argparse
from itertools import product
from math import lcm

from sympy import I, Poly, cancel, expand, gcd, isprime

from EFERungeAC import model, x, y

# These functions use the original (x,y), before the inversion in EFERungeAC.py.
# Entries give (x exponent, y exponent, coefficient) for one member of each
# reciprocal pair. Complete the other member with the indicated symmetry.
CASES = (
    ("A", (1, 1, 1), 1, [(4,1,2),(4,-1,2),(3,0,-4),(2,1,4),(2,-1,8),(1,0,-6),(0,1,5)]),
    ("A", (1, 1,-1),-1, [(4,1,2),(4,-1,2),(3,0,4),(2,1,4),(2,-1,8),(1,0,2),(0,1,-3)]),
    ("C", (-1,1, 1), 1, [(2,1,2),(2,-1,-1),(1,0,1)]),
    ("C", (-1,-1,-1),1, [(2,1,2),(2,-1,1),(1,0,-1)]),
)
INERT = (3, 11, 19)
UNITS = ((1, 0), (-1, 0), (0, 1), (0, -1))
DYADIC = 64

def laurent(P):
    result = []
    for term in expand(P).as_ordered_terms():
        if term == 0:
            continue
        exps = term.as_powers_dict()
        a,b = int(exps.get(x,0)),int(exps.get(y,0))
        c = cancel(term/(x**a*y**b))
        assert c.is_Rational
        result.append((a,b,c))
    return result

def nonpositive_chart(F,H,var):
    axis = 0 if var == x else 1
    exps = laurent(H)
    high = max((t[axis] for t in exps),default=0)
    degree = Poly(F,var).degree()
    head = expand(F).coeff(var,degree)
    remainder,quotient = H,0
    for k in range(high,0,-1):
        q = cancel(remainder.coeff(var,k)/head)*var**(k-degree)
        laurent(q)
        remainder = expand(remainder-q*F)
        quotient = expand(quotient+q)
    assert all(t[axis] <= 0 for t in laurent(remainder))
    assert expand(H-remainder-quotient*F) == 0
    return remainder,quotient

def charts_and_scale(F,H):
    formulas = [H]
    for v in (x,y):
        for inverse in (False,True):
            if inverse:
                equation = expand(v**Poly(F,v).degree()*F.subs(v,1/v))
                value = expand(H.subs(v,1/v))
            else:
                equation,value = F,H
            formulas.extend(nonpositive_chart(equation,value,v))
    return lcm(*(int(c.q) for formula in formulas for _,_,c in laurent(formula)))

def mul(z, w):
    a,b = z
    c,d = w
    return a*c-b*d,a*d+b*c

def phase(t, modulus):
    """The square of (1+it)/(1-it), in residue coordinates."""
    s = t*t
    inverse = pow((1+s)**2,-1,modulus)
    return ((1-6*s+s*s)*inverse%modulus,4*t*(1-s)*inverse%modulus)

def phase_pool(modulus):
    if modulus == DYADIC:
        # A Gaussian unit makes the real coordinate odd and the imaginary
        # coordinate even, leaving the phase unchanged. For even t the
        # value is periodic modulo modulus/4.
        return sorted({phase(t,modulus) for t in range(0,modulus//4,2)})
    assert modulus % 4 == 3 and isprime(modulus)
    # The omitted projective slope (0:1) gives phase 1 as well.
    return sorted({phase(t,modulus) for t in range(modulus)})

def integer_terms(P):
    terms = laurent(P)
    assert all(c.q == 1 for _,_,c in terms)
    return [(a,b,int(c)) for a,b,c in terms]

def evaluations(terms, x_values, y_values, modulus):
    """Evaluate integer Laurent polynomials on norm-one residues."""
    x_degree = max(abs(a) for a,_,_ in terms)
    y_degree = max(abs(b) for _,b,_ in terms)
    def powers(z,n):
        result = {0:(1,0)}
        for k in range(1,n+1):
            a,b = mul(result[k-1],z)
            result[k] = (a%modulus,b%modulus)
            result[-k] = (a%modulus,-b%modulus)
        return result
    for px,py in product((powers(z,x_degree) for z in x_values),
                         (powers(w,y_degree) for w in y_values)):
        a,b = 0,0
        for i,j,c in terms:
            r,s = mul(px[i],py[j])
            a += c*r
            b += c*s
        yield a%modulus,b%modulus

def rotate(kind, signs, u):
    s,t,v = signs
    if u[0]:
        return (1,0),(s,u[0]*t,v)
    return (0,1 if kind == "A" else -1),(-s,u[1]*t,-v if kind == "A" else v)

def as_gaussian(pair):
    return pair[0]+I*pair[1]

def residue_values(F,H,u,v,modulus):
    pool = phase_pool(modulus)
    xs = [mul(u,z) for z in pool]
    ys = [mul(v,z) for z in pool]
    eq = evaluations(F,xs,ys,modulus)
    values = evaluations(H,xs,ys,modulus)
    return {value for check,value in zip(eq,values,strict=True) if check == (0,0)}

def values_on_axis(F,H,u,v,symmetry):
    equation,value = integer_terms(F),integer_terms(H)
    bound = sum(abs(c) for _,_,c in value)
    zs = {(k,0) if symmetry == 1 else (0,k) for k in range(-bound,bound+1)}
    counts = []
    for m in (DYADIC,*INERT):
        allowed = residue_values(equation,value,u,v,m)
        zs = {(a,b) for a,b in zs if (a%m,b%m) in allowed}
        counts.append((m,len(allowed),len(zs)))
        if not zs:
            break
    return zs,bound,counts

def exact_fiber(F,H,z):
    terms = laurent(H)
    excluded_monomial = x**max(0,-min(a for a,_,_ in terms))*y**max(0,-min(b for _,b,_ in terms))
    equation = expand(excluded_monomial*(H-z))
    R = Poly(F,y).resultant(Poly(equation,y)).expand()
    assert R != 0, (F,H,z)
    field = {"extension": I}
    witnesses = []
    for xx in Poly(R,x,**field).ground_roots():
        if xx == 0:
            continue
        common = gcd(Poly(F.subs(x,xx),y,**field),Poly(equation.subs(x,xx),y,**field))
        assert not common.is_zero
        for yy in common.ground_roots():
            if yy != 0:
                witnesses.append((xx,yy))
    return witnesses

def run(families):
    coverage = set()
    nonempty = 0
    for kind,signs,symmetry,terms in CASES:
        name = kind+"".join("+" if j == 1 else "-" for j in signs)
        if families and name not in families:
            continue
        F = model(kind,*signs).as_expr()
        h = sum(c*(x**i*y**j+symmetry*x**(-i)*y**(-j)) for i,j,c in terms)
        d = charts_and_scale(F,h)
        H = expand(d*h)
        print(name,"common denominator",d,"symmetry",symmetry,flush=True)
        for u in UNITS:
            v,actual = rotate(kind,signs,u)
            transported = F.subs({x:as_gaussian(u)*x,y:as_gaussian(v)*y},simultaneous=True)
            assert Poly(transported,x,y,extension=I).monic() == Poly(model(kind,*actual).as_expr(),x,y,extension=I).monic()
            assert (kind,actual) not in coverage
            coverage.add((kind,actual))
            zs,bound,counts = values_on_axis(F,H,u,v,symmetry)
            print("rotation",u,v,"physical signs",actual,"bound",bound,"sieve",counts,flush=True)
            print("values",sorted(zs),flush=True)
            nonempty += bool(zs)
            for a,b in sorted(zs):
                z = a+I*b
                witnesses = exact_fiber(F,H,z)
                print("fiber",z,witnesses,flush=True)
                for xx,yy in witnesses:
                    assert F.subs({x:xx,y:yy},simultaneous=True).expand() == 0
                    assert (H.subs({x:xx,y:yy},simultaneous=True)-z).expand() == 0
                    assert xx**4 == 1 and yy**4 == 1, (name,u,z,xx,yy)
    if not families:
        assert coverage == set(product(("A","C"),product((1,-1),repeat=3)))
        assert nonempty == 12
    print("Covered",len(coverage),"signs with",nonempty,"nonempty value sets. All exact fibers are torsion.",flush=True)

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("family",nargs="*")
    run(parser.parse_args().family)
