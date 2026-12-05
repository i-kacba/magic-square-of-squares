"""Generate candidate coefficient lists and mod-13 Bézout witnesses."""

from itertools import product

from sympy import Poly, discriminant, symbols


x, y = symbols("x y")


def branch(s, t, v, is_d):
    if is_d:
        a = -s*v*x**4 - v*x**8
        b = -s*t*x + t*v*x**7 + t*x**5
        c = -2*s*x**8 + 2*s
        d = s*t*x**7 - t*v*x - t*x**3
        e = s*v*x**4 + v
    else:
        a = t*x**7 - 2*s*x**4
        b = s*v - t*v*x**3 - v*x**8
        c = -s*t*x**7 + s*t*x
        d = -s*v*x**8 + t*v*x**5 + v
        e = 2*s*x**4 - t*x
    return a*y**4 + b*y**3 + c*y**2 + d*y + e


def ascending(poly):
    return "[" + ", ".join(str(int(c)) for c in reversed(poly.all_coeffs())) + "]"


print("import EFEBDBranchCoeffs\n")
print("/-! Candidate data for the exact branch discriminants and mod-13 Bézout witnesses. -/\n")
print("namespace EFEBDBranch\n")
print("structure CertificateData where")
print("  coefficients : List ℤ")
print("  u : List ℤ")
print("  v : List ℤ\n")
print("def certificateData : Bool → Bool → Bool → Bool → CertificateData")
for is_d in (False, True):
    for s, t, v in product((1, -1), repeat=3):
        disc = Poly(27*discriminant(branch(s, t, v, is_d), y), x)
        if is_d:
            disc = disc.exquo(Poly(x*x, x))
        assert disc.degree() == (44 if is_d else 48) and disc.TC() != 0
        mod = Poly(disc, x, modulus=13)
        u, bezv, g = mod.gcdex(mod.diff())
        assert g == Poly(1, x, modulus=13) and mod.degree() == disc.degree()
        flags = ", ".join(str(b).lower() for b in (is_d, s < 0, t < 0, v < 0))
        print(f"  | {flags} =>")
        print(f"    ⟨{ascending(disc)},")
        print(f"     {ascending(u)},")
        print(f"     {ascending(bezv)}⟩")
print("\nend EFEBDBranch")
