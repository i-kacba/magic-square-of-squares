"""Emit candidate data. Lean checks all identities and finite predicates independently."""
from itertools import product
from math import isqrt
import sys

from sympy import I, Poly, ZZ, expand_complex, symbols

X, Y = symbols("x y", real=True)
PRIMES = (17, 41, 73, 89, 97, 113, 137, 193)
SIGNS = list(product((1, -1), repeat=3))


def polynomial(z):
    return Poly(z, X, Y, domain=ZZ)


def parts(z):
    return tuple(map(polynomial, expand_complex(z).as_real_imag()))


def data(p, first):
    a = next(u + I*v for u in range(1, isqrt(p) + 1, 2)
             for v in range(2, isqrt(p) + 1, 2) if u*u + v*v == p)
    c = X + I*Y
    u, v = a.conjugate(), c.conjugate()
    cols = (u**8*v**4, u**8*c**4, a**6*u**2*c**2*v**2, a**8*c**4) if first else (
        u**8*v**4, a**8*c**4, a**2*u**6*c**2*v**2, a**8*v**4)
    cols = [parts(z) for z in cols]
    axial = parts((a*c)**2)
    for s, t, j in SIGNS:
        left = [cols[0][i] + s*cols[1][i] - t*cols[2][i] for i in range(2)]
        right = [cols[0][i] - s*cols[1][i] - j*cols[3][i] for i in range(2)]
        det = left[0]*right[1] - left[1]*right[0]
        axis = "none"
        cut = j == s if first else j == -1
        if cut:
            im = t == -s if first else t == 1
            axis = "some true" if im else "some false"
            det = det.exquo(axial[im])
        content, q = det.primitive()
        degree = q.total_degree()
        coeffs = [q.coeff_monomial(X**i * Y**(degree-i)) for i in range(degree, -1, -1)]
        ell = next(n for n in range(3, 192) if all(n%d for d in range(2, isqrt(n)+1))
                   and coeffs[0] % n and all(q.eval({X: k, Y: 1}) % n for k in range(n)))
        yield s, t, j, ell, content, axis, coeffs


def emit(p):
    u, v = next((u, v) for u in range(1, isqrt(p) + 1, 2)
                for v in range(2, isqrt(p) + 1, 2) if u*u + v*v == p)
    print(f"def data{p} (first s t v : Bool) : Data :=")
    print("  match first, s, t, v with")
    for first in (True, False):
        for s, t, j, ell, content, axis, coeffs in data(p, first):
            sign = ", ".join(["true" if first else "false"] +
                             ["true" if k == -1 else "false" for k in (s, t, j)])
            print(f"  | {sign} => ⟨{ell}, {content}, {axis}, {coeffs}⟩")
    print(f"""
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem data{p}_valid (first s t v : Bool) :
    (data{p} first s t v).Valid first s t v ⟨{u}, {v}⟩ := by
  cases first <;> cases s <;> cases t <;> cases v
  all_goals
    refine ⟨by decide, by decide, by decide, ?_, ?_⟩
    · intro x y
      rw [det_coords]
      norm_num [data{p}, axisValue, eval, errorPlus, errorMinus, signed, proj,
        Zsqrtd.re_mul, Zsqrtd.im_mul, pow_succ, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring
    · dsimp only [data{p}]
      apply noRoot_of_fin <;> decide +kernel
""")


def main():
    group = sys.argv[1]
    if group == "17":
        primes = PRIMES[:1]
    elif group == "other":
        primes = PRIMES[1:]
    else:
        raise ValueError(f"unknown group: {group}")
    print("""import EFESaturatedCertificateCore

/-! Generated coefficient tables. The Lean proofs check the integral identities,
coefficient gcds and modular exclusions for every row. -/
namespace ThreePrimeResidual.EFESaturatedCertificate

open FullPrime

""")
    for p in primes:
        emit(p)
    for p in primes:
        print(f"#print axioms data{p}_valid")
    print("end ThreePrimeResidual.EFESaturatedCertificate")


if __name__ == "__main__":
    main()

