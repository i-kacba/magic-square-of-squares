import MagicSquareResearch.MixedAbelSpecializationDenominator
import MagicSquareResearch.MixedChabautyDiskCharts
import Mathlib.Algebra.Polynomial.Reverse

/-! Clear a common power of the reciprocal abscissa on the infinity chart. -/
namespace MagicSquareCenter.MixedAbelSpecialization

open Polynomial MixedCantorLog MixedChabautyDisk
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "k" => ZMod 7

/-- This polynomial reflection clears the common power `v^(n+3)` from
`b(1/v,w/v^3)`. The fixed reflection widths commute with reduction even
when a leading coefficient disappears. -/
def reciprocalEvaluation {A : Type*} [CommRing A] [Algebra O A]
    (n : ℕ) (b : Integral) (v w : A) : A :=
  aeval v (b.re.reflect (n+3))+aeval v (b.im.reflect n)*w

private theorem reflected_evaluation {A : Type*} [Field A] [Algebra O A]
    {v : A} (vn : v≠0) (n : ℕ) (p : O[X]) (le : p.natDegree≤n) :
    aeval v (p.reflect n) = aeval v⁻¹ p * v^n := by
  let : Invertible v⁻¹ := invertibleOfNonzero (inv_ne_zero vn)
  have E := eval₂_reflect_mul_pow (algebraMap O A) v⁻¹ n p le
  rw [invOf_eq_inv,inv_inv,inv_pow,←aeval_def,←aeval_def,←div_eq_mul_inv] at E
  exact (div_eq_iff (pow_ne_zero _ vn)).mp E

/-- Field interpretation of the common-power clearing at infinity. -/
theorem reciprocalEvaluation_matches {A : Type*} [Field A] [Algebra O A]
    {v w : A} (vn : v ≠ 0) (n : ℕ) (b : Integral)
    (re : b.re.natDegree≤n+3) (im : b.im.natDegree≤n) :
    reciprocalEvaluation n b v w =
      v^(n+3)*(aeval v⁻¹ b.re + aeval v⁻¹ b.im*(w/v^3)) := by
  unfold reciprocalEvaluation
  rw [reflected_evaluation vn (n+3) _ re,reflected_evaluation vn n _ im,pow_add]
  field_simp [vn]

private theorem reflect_reduction (p : O[X]) (n : ℕ) :
    (p.reflect n).map residue7 = (p.map residue7).reflect n := by
  ext i
  simp only [coeff_map,coeff_reflect]

private theorem infinity_degree_seven :
    ((infinityPolynomial O).map residue7).natDegree = 5 := by
  rw [show (infinityPolynomial O).map residue7=infinityPolynomial k by
    simp [infinityPolynomial]]
  unfold infinityPolynomial
  compute_degree!

/-- The actual denominator cleared in the infinity chart has nonzero
residue. The ordinate in that chart is the parameter. -/
theorem infinity_denominator_nonzero {v : O⟦X⟧}
    (eq : (PowerSeries.X : O⟦X⟧)^2 = aeval v (infinityPolynomial O))
    (n : ℕ) {b : Integral} (hb : reduction b≠0) :
    (reciprocalEvaluation n b v PowerSeries.X).map (IsLocalRing.residue O)≠0 := by
  apply chart_denominator_nonzero infinity_degree_seven eq (parameter_nonconstant_of_ordinate eq)
  rw [reflect_reduction,reflect_reduction]
  exact (primitive_coordinates hb).imp (mt reflect_eq_zero_iff.mp) (mt reflect_eq_zero_iff.mp)

/-- Pull back the same residue unit in the reciprocal chart. -/
theorem reciprocal_adjusted_numerator {v : O⟦X⟧} (n : ℕ)
    {a b d : Integral} {c : Oˣ} (h : a-base (C (c : O))*b=uniformizer*d) :
    reciprocalEvaluation n a v PowerSeries.X -
      PowerSeries.C (c : O)*reciprocalEvaluation n b v PowerSeries.X =
      PowerSeries.C (7 : O)*reciprocalEvaluation n d v PowerSeries.X := by
  have E := congrArg (fun z : Integral => reciprocalEvaluation n z v PowerSeries.X) h
  simp only [reciprocalEvaluation,uniformizer,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub,
    QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,base_re,base_im,mul_zero,zero_mul,
    add_zero,reflect_sub,reflect_C_mul,map_sub,map_mul,aeval_C,
    PowerSeries.algebraMap_eq] at E
  unfold reciprocalEvaluation
  linear_combination E

/-- Clearing a common power of the reciprocal coordinate preserves the
exact divisibility of the adjusted numerator. -/
theorem infinity_prepared_inputs {v : O⟦X⟧}
    (eq : (PowerSeries.X : O⟦X⟧)^2=aeval v (infinityPolynomial O))
    (n : ℕ) {a b : Integral} (hb : reduction b≠0)
    (assoc : Associated (reduction a) (reduction b)) :
    ∃ (c : Oˣ) (N : O⟦X⟧),
      reciprocalEvaluation n a v PowerSeries.X -
          PowerSeries.C (c : O)*reciprocalEvaluation n b v PowerSeries.X =
        PowerSeries.C (7 : O)*N ∧
      (reciprocalEvaluation n b v PowerSeries.X).map (IsLocalRing.residue O)≠0 := by
  obtain ⟨c,d,h⟩ := subtract_residue_constant assoc
  exact ⟨c,reciprocalEvaluation n d v PowerSeries.X,reciprocal_adjusted_numerator n h,
    infinity_denominator_nonzero eq n hb⟩

#print axioms reciprocalEvaluation_matches
#print axioms infinity_denominator_nonzero
#print axioms infinity_prepared_inputs

end
end MagicSquareCenter.MixedAbelSpecialization

