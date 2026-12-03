import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

/-! The exact quartic discriminant, with an integral normalization. -/

namespace EFEBDBranch
open Polynomial

noncomputable def quartic {R : Type*} [CommRing R] (a b c d e : R) : R[X] :=
  monomial 4 a + monomial 3 b + monomial 2 c + monomial 1 d + monomial 0 e

theorem quartic_degree {R : Type*} [CommRing R] {a b c d e : R} (ha : a ≠ 0) :
    (quartic a b c d e).natDegree = 4 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp [quartic, coeff_monomial, show 4 ≠ n by omega, show 3 ≠ n by omega,
      show 2 ≠ n by omega, show 1 ≠ n by omega, coeff_C_of_ne_zero (show n ≠ 0 by omega)]
  · simpa [quartic, coeff_monomial] using ha

def invariantI {R : Type*} [CommRing R] (a b c d e : R) : R :=
  12*a*e + c^2 - 3*b*d

def invariantJ {R : Type*} [CommRing R] (a b c d e : R) : R :=
  72*a*c*e + 9*b*c*d - 27*a*d^2 - 27*b^2*e - 2*c^3

def discr27 {R : Type*} [CommRing R] (a b c d e : R) : R :=
  4*(invariantI a b c d e)^3 - (invariantJ a b c d e)^2

set_option linter.style.whitespace false in
private theorem sylvester4 {R : Type*} [CommRing R] {f : R[X]} (hf : f.natDegree = 4) :
    f.sylvesterDeriv.reindex (finCongr <| by rw [hf]) (finCongr <| by rw [hf]) =
    !![f.coeff 0,         0,          0,       f.coeff 1,             0,             0,            0;
       f.coeff 1, f.coeff 0,          0,   2 * f.coeff 2,     f.coeff 1,             0,            0;
       f.coeff 2, f.coeff 1,  f.coeff 0,   3 * f.coeff 3, 2 * f.coeff 2,     f.coeff 1,            0;
       f.coeff 3, f.coeff 2,  f.coeff 1,   4 * f.coeff 4, 3 * f.coeff 3, 2 * f.coeff 2,    f.coeff 1;
       f.coeff 4, f.coeff 3,  f.coeff 2,               0, 4 * f.coeff 4, 3 * f.coeff 3, 2 * f.coeff 2;
               0, f.coeff 4,  f.coeff 3,               0,             0, 4 * f.coeff 4, 3 * f.coeff 3;
               0,         0,          1,               0,             0,             0,            4] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sylvesterDeriv, hf, sylvester, Fin.addCases, Fin.cast, coeff_derivative, mul_comm]

set_option maxHeartbeats 6000000 in
/-- The invariant expression is exactly 27 times Mathlib's discriminant. -/
theorem discr27_eq {R : Type*} [CommRing R] {f : R[X]} (hf : f.natDegree = 4) :
    27*f.discr = discr27 (f.coeff 4) (f.coeff 3) (f.coeff 2) (f.coeff 1) (f.coeff 0) := by
  let e : Fin ((f.natDegree - 1) + f.natDegree) ≃ Fin 7 := finCongr (by rw [hf])
  rw [discr, ← Matrix.det_reindex_self e, sylvester4 hf]
  simp [Matrix.det_succ_row_zero (n := 6), Matrix.det_succ_row_zero (n := 5),
    Matrix.det_succ_row_zero (n := 4), Matrix.det_succ_row_zero (n := 3), Fin.succAbove,
    Matrix.det_fin_three, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ, hf,
    discr27, invariantI, invariantJ]
  ring

theorem quartic_discr27 {R : Type*} [CommRing R] {a b c d e : R} (ha : a ≠ 0) :
    27*(quartic a b c d e).discr = discr27 a b c d e := by
  rw [discr27_eq (quartic_degree ha)]
  norm_num [quartic, coeff_monomial]

end EFEBDBranch
