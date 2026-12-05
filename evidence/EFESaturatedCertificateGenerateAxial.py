"""Emit explicit candidate cofactors for the factorable A/C determinants."""
from itertools import product

from sympy import Poly, symbols

A, U, C, V = symbols("A U C V")
VARIABLES = (A, U, C, V)
STAR = {A: U, U: A, C: V, V: C}


def quotient(first, s, t, v):
    if not (v == s if first else v == -1):
        return "0"
    if first:
        a, b, c, d = U**4*V**2, U**4*C**2, A**3*U*C*V, A**4*C**2
    else:
        a, b, c, d = U**4*V**2, A**4*C**2, A*U**3*C*V, A**4*V**2
    left, right = a + s*b - t*c, a - s*b - v*d
    cross = left.xreplace(STAR)*right - left*right.xreplace(STAR)
    imag = t == -s if first else t == 1
    divisor = A*C - U*V if imag else A*C + U*V
    coeffs = Poly(cross, *VARIABLES, domain="ZZ").exquo(Poly(divisor, *VARIABLES, domain="ZZ"))
    terms = []
    for exps, k in coeffs.terms():
        factors = [f"{z}^{e}" if e > 1 else str(z) for z, e in zip(VARIABLES, exps) if e]
        if abs(k) != 1:
            factors.insert(0, str(abs(k)))
        terms.append(("-" if k < 0 else "+", "*".join(factors)))
    return ("" if terms[0][0] == "+" else "-") + terms[0][1] + "".join(
        f" {sign} {term}" for sign, term in terms[1:])


print("""import EFESaturatedCertificateCore

namespace ThreePrimeResidual.EFESaturatedCertificate

set_option maxHeartbeats 2000000 in
/-- Gaussian cofactor of the signed cross product in the eight axial cases. -/
def quotient {R : Type*} [CommRing R] (first s t v : Bool) (A U C V : R) : R :=
  match first, s, t, v with""")
for first in (True, False):
    for s, t, v in product((1, -1), repeat=3):
        choice = ", ".join(str(flag).lower() for flag in (first, s < 0, t < 0, v < 0))
        print(f"  | {choice} => {quotient(first, s, t, v)}")
print("\nend ThreePrimeResidual.EFESaturatedCertificate")

