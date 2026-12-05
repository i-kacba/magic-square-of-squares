"""Boundary resultants for the original larger A/C Runge functions."""

from math import lcm

from sympy import Poly, QQ, factor, symbols

from EFERungeAC import flipped, model, x, y

CASES = (
    ("A", (1, 1, 1), 712*x**5*y**2 + 712*x**5 + 704*x**4*y**3 - 720*x**4*y
     - 176*x**3*y**2 - 192*x**3 - 312*x**2*y + 4*x*y**2 + 428*x + 352*y**3 + 81*y),
    ("A", (1, 1, -1), 712*x**5*y**2 + 712*x**5 - 832*x**4*y**3 + 592*x**4*y
     - 208*x**3*y**2 + 32*x**3 - 408*x**2*y + 60*x*y**2 - 844*x + 416*y**3 + 209*y),
    ("C", (-1, 1, 1), 2*x**5*y**2 - 4*x**5 - 5*x**4*y**3 + 8*x**4*y
     - 5*x**3*y**2 + 16*x**3 + 12*x**2*y - 9*x*y**2 + 52*x + 10*y**3 + 13*y),
    ("C", (-1, -1, -1), 2*x**5*y**2 + 4*x**5 + x**4*y**3 + x**3*y**2
     + 5*x*y**2 + 8*x + 2*y**3 - 9*y),
)

def coeffs(polynomial, var, inv=False):
    data = {}
    other = y if var == x else x
    for (power,), coefficient in Poly(polynomial, var).terms():
        data[power] = {(k[0],): c for k, c in Poly(coefficient, other, domain=QQ).terms()}
    polynomials = {i: Poly.from_dict(d, other, domain=QQ).as_expr() for i, d in data.items()}
    if inv:
        highest = max(polynomials)
        return {highest-i: p for i, p in polynomials.items()}
    return polynomials

def opposite_chart(F, H, var):
    """Use Laurent division to cancel all positive powers of var."""
    equation = coeffs(F, var)
    remaining = coeffs(H, var)
    other = y if var == x else x
    degree = max(equation)
    head = Poly(equation[degree], other, domain=QQ)
    head_shift = min(i for (i,), _ in head.terms())
    core = head.exquo(Poly(other**head_shift, other, domain=QQ))
    for k in range(max(remaining), 0, -1):
        scaled = Poly((remaining.get(k, 0) * other**64).expand(), other, domain=QQ)
        quotient = scaled.exquo(core)
        term = quotient.as_expr() / other**(64 + head_shift)
        for i, c in equation.items():
            dest = k + i - degree
            remaining[dest] = (remaining.get(dest, 0) - c*term).expand()
        assert remaining[k] == 0
    return sum(c*var**k for k, c in remaining.items()).expand()

def den(H):
    return lcm(*(int(term.as_coeff_Mul()[0].q) for term in H.expand().as_ordered_terms()))

def strip_unit(F, var):
    """Remove only an invertible monomial factor on the residual torus."""
    p = Poly(F, var, domain=QQ)
    shift = min(i for (i,), c in p.terms() if c)
    return p.exquo(Poly(var**shift, var, domain=QQ))

def catalogue():
    for kind, signs, H in CASES:
        F = flipped(model(kind, *signs), True).as_expr()
        X,Y = (opposite_chart(F, H, v) for v in (x, y))
        d = lcm(*(den(P) for P in (H, X, Y)))
        yield kind, signs, F, H, X, Y, d

def inspect():
    z = symbols("z")
    for kind, signs, F, H, X, Y, d in catalogue():
        print(kind, signs, "scale", d, "F", F, flush=True)
        for var, opposite in ((x, X), (y, Y)):
            other = y if var == x else x
            for inv, presentation in ((False, H), (True, opposite)):
                face = strip_unit(coeffs(F, var, inv)[0], other)
                terms = [term for term in presentation.as_ordered_terms()
                         if term.as_powers_dict().get(var, 0) == 0]
                value = sum(terms)
                print("face", var, "infinity" if inv else "zero", "equation", face.as_expr(),
                      "value", value, flush=True)
                reduced = sum((c * (Poly(other,other,domain=QQ)**int(k) if k >= 0
                                    else (Poly(other,other,domain=QQ).invert(face))**(-int(k)))).rem(face).as_expr()
                              for term in value.expand().as_ordered_terms()
                              for c, k in [(term.as_coeff_Mul()[0], term.as_powers_dict().get(other,0))])
                R = factor(face.resultant(Poly(d*reduced-z, other)))
                print("reduced", reduced, "resultant", R, flush=True)

if __name__ == "__main__":
    inspect()
