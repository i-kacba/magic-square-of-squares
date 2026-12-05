"""Tiny Abel–Jacobi logarithms on the D(-,+,+) quotient, with known points only."""
from fractions import Fraction
from itertools import product

from sympy import Poly, discriminant, symbols

# Ascending monomials in k,l of the (3,3) model.
F = {
    (1, 3): 1, (2, 3): -9,
    (3, 2): 3, (2, 2): -4, (1, 2): 4, (0, 2): 1,
    (3, 1): 3, (2, 1): 20, (1, 1): -4, (0, 1): -3,
    (2, 0): 3, (1, 0): 1,
}
SECTION = (1,3,0,3)
SECTION_POINTS = (
    (None,0), (0,3), (1,-1), (Fraction(-1,3),Fraction(1,3)),
    (Fraction(1,3),1), (Fraction(1,9),None),
)
POINT_A = (0,3)
POINT_B = (Fraction(5,3),Fraction(-9,7))
BOUNDARY_POINTS = ((Fraction(-1,3),0), (None,-1))
BASIS = tuple(product(range(2), repeat=2))


def eval_model(values, inverse, deriv=None):
    total = 0
    for (i, j), c in F.items():
        exponents = [3-i if inverse[0] else i, 3-j if inverse[1] else j]
        if deriv is not None:
            c *= exponents[deriv]
            if not c:
                continue
            exponents[deriv] -= 1
        total += c * values[0]**exponents[0] * values[1]**exponents[1]
    return total


def chart(q):
    return tuple(v is None for v in q)


def mod_point(point, p):
    def coordinate(v):
        if v is None or Fraction(v).denominator % p == 0:
            return None
        v = Fraction(v)
        return v.numerator * pow(v.denominator, -1, p) % p
    return tuple(coordinate(v) for v in point)


def chart_coordinates(point, inverse, modulus):
    values = []
    for v, inv in zip(point, inverse):
        if inv:
            v = Fraction(0) if v is None else 1/Fraction(v)
        v = Fraction(v)
        values.append(v.numerator * pow(v.denominator, -1, modulus) % modulus)
    return tuple(values)


def canonical_values(values, inverse):
    return tuple(values[0]**(1-i if inverse[0] else i) *
                 values[1]**(1-j if inverse[1] else j) for i, j in BASIS)


def first_log(new, old, q, p):
    """log([new-old])/p modulo p in the adjunction basis."""
    inverse = chart(q)
    modulus = p*p
    a = chart_coordinates(new, inverse, modulus)
    b = chart_coordinates(old, inverse, modulus)
    q = tuple(0 if v is None else v for v in q)
    return first_log_chart(a, b, q, inverse, p)


def first_log_chart(a, b, q, inverse, p):
    assert eval_model(a, inverse) % (p*p) == eval_model(b, inverse) % (p*p) == 0
    assert all((u-v) % p == 0 for u,v in zip(a,b))
    sign = (-1)**sum(inverse)
    dk, dl = ((u-v)//p for u,v in zip(a,b))
    gk = eval_model(q, inverse, 0) % p
    gl = eval_model(q, inverse, 1) % p
    if gl:
        scalar = sign * dk * pow(gl, -1, p)
    else:
        scalar = -sign * dl * pow(gk, -1, p)
    return tuple(scalar*c % p for c in canonical_values(q, inverse))


def section_value(coeffs, values, inverse, deriv=None):
    total = 0
    for (i,j), c in zip(BASIS, coeffs):
        exponents = [1-i if inverse[0] else i, 1-j if inverse[1] else j]
        if deriv is not None:
            c *= exponents[deriv]
            if not c:
                continue
            exponents[deriv] -= 1
        total += c * values[0]**exponents[0] * values[1]**exponents[1]
    return total


def section_log(point, q, coefficients, p):
    inverse = chart(q)
    base = tuple(0 if v is None else v for v in q)
    fk,fl = (eval_model(base,inverse,d)%p for d in (0,1))
    hk,hl = (section_value(coefficients,base,inverse,d)%p for d in (0,1))
    det = (fk*hl-fl*hk)%p
    if not det:
        return None
    f = eval_model(base,inverse)
    h = section_value(coefficients,base,inverse)
    assert f%p == h%p == 0
    alpha = (fl*(h//p)-hl*(f//p))*pow(det,-1,p) % p
    beta = (hk*(f//p)-fk*(h//p))*pow(det,-1,p) % p
    old = (base[0]+p*alpha,base[1]+p*beta)
    assert section_value(coefficients,old,inverse)%(p*p) == 0
    return first_log_chart(chart_coordinates(point,inverse,p*p),old,base,inverse,p)


def good_reduction_at_five():
    k,l = symbols("k l")
    f = sum(c*k**i*l**j for (i,j),c in F.items())
    disc = Poly(discriminant(f,l), k)
    H = disc.exquo(Poly((3*k-1)**2,k))
    h = Poly(H, modulus=5)
    assert h.degree() == 10 and Poly(disc,modulus=5).degree() == 12
    assert h.gcd(h.diff()).degree() == h.gcd(Poly(3*k-1,k,modulus=5)).degree() == 0
    assert Poly(f.subs(k,Fraction(1,3)),l) == Poly(-Fraction(2,3)*(l-1)**3,l)
    assert f.diff(k).subs({k: Fraction(1,3),l: 1}) == Fraction(32,3)
    print("Good reduction at 5: simple discriminant roots and a smooth triple fiber.")


def main():
    p = 5
    good_reduction_at_five()
    for pt in (*SECTION_POINTS,POINT_B,*BOUNDARY_POINTS):
        coords = tuple(0 if v is None else v for v in pt)
        assert eval_model(coords, chart(pt)) == 0
    residue = mod_point(POINT_A,p)
    assert residue == mod_point(POINT_B,p) == (0,3)
    first = first_log(POINT_A,POINT_B,residue,p)

    reductions = [mod_point(pt,p) for pt in SECTION_POINTS]
    assert len(set(reductions)) == 6
    logs = [section_log(pt,q,SECTION,p) for pt,q in zip(SECTION_POINTS,reductions)]
    assert all(v is not None for v in logs)
    for pt,q,v in zip(SECTION_POINTS,reductions,logs):
        print("section point", pt, "residue", q, "tiny log / 5", v)
    second = tuple(sum(col)%p for col in zip(*logs))
    assert first == (1,3,0,0) and second == (4,4,0,3)
    minor = (first[0]*second[1]-first[1]*second[0])%p
    assert minor == 2
    print("independent logarithms / 5:", first, second, "minor", minor)

    disks = tuple(mod_point(pt,p) for pt in BOUNDARY_POINTS)
    assert disks == ((3,0),(None,4))
    evals = [canonical_values(tuple(0 if v is None else v for v in q),chart(q)) for q in disks]
    # The third basis vector is already orthogonal to the two logarithms.
    assert first[2] == second[2] == 0
    assert all(vector[2]%p for vector in evals)
    print("physical disk evaluations:", evals, "the third coordinate is nonzero at both.")


if __name__ == "__main__":
    main()
