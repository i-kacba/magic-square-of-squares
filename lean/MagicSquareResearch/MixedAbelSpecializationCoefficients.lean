import MagicSquareResearch.MixedAbelSpecializationCurve
import Mathlib.RingTheory.PowerSeries.Basic

/-! A residue unit lifts to a scalar unit, and subtracting that constant
makes the two polynomial coordinates visibly small coefficient by coefficient. -/
namespace MagicSquareCenter.MixedAbelSpecialization

open Polynomial MixedCantorLog
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]

/-- If the normalized residues are associated, subtracting a lift of their
constant ratio leaves a numerator divisible by seven in the integral model. -/
theorem subtract_residue_constant {a b : Integral}
    (assoc : Associated (reduction a) (reduction b)) :
    ∃ (c : Oˣ) (d : Integral),
      a-base (C (c : O))*b = uniformizer*d := by
  obtain ⟨u,hu⟩ := assoc.symm
  obtain ⟨k,kn,e⟩ := coordinate_unit_constant u.isUnit
  obtain ⟨q,hq⟩ := ZMod.ringHom_surjective residue7 k
  have unit : IsUnit q := by
    by_contra nu
    have H : q∈IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).mpr nu
    rw [←PadicInt.ker_toZMod] at H
    exact kn (hq ▸ RingHom.mem_ker.mp H)
  obtain ⟨c,hc⟩ := unit
  let z := a-base (C (c : O))*b
  have hred : reduction z = 0 := by
    dsimp only [z,reduction]
    rw [map_sub,map_mul,coefficientMap_base,map_C,hc,hq,←e,mul_comm]
    change reduction a - reduction b * (u : Special) = 0
    rw [hu,sub_self]
  have H : z∈Ideal.span {uniformizer} := by
    rw [←reduction_kernel,RingHom.mem_ker]
    exact hred
  obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp H
  exact ⟨c,d,hd⟩

private theorem scale_seven_norm (x : O) : ‖(7 : O)*x‖ ≤ (1 : ℝ)/7 := by
  rw [norm_mul,show ‖(7 : O)‖ = (1 : ℝ)/7 from by
    simpa [one_div] using (PadicInt.norm_p (p := 7))]
  exact mul_le_of_le_one_right (by norm_num) (PadicInt.norm_le_one x)

/-- In the basis `1,Y`, both coordinate polynomials of the adjusted
numerator have every coefficient bounded by `1/7`. -/
theorem numerator_coefficients_small {a b : Integral}
    (assoc : Associated (reduction a) (reduction b)) :
    ∃ c : Oˣ, let h := a-base (C (c : O))*b
      (∀ i : ℕ, ‖h.re.coeff i‖ ≤ (1 : ℝ)/7) ∧
        ∀ i : ℕ, ‖h.im.coeff i‖ ≤ (1 : ℝ)/7 := by
  obtain ⟨c,d,h⟩ := subtract_residue_constant assoc
  refine ⟨c,?_⟩
  dsimp only
  rw [h]
  constructor
  · intro i
    change ‖(base (C (7 : O))*d).re.coeff i‖ ≤ (1 : ℝ)/7
    simpa only [QuadraticAlgebra.re_mul,base_re,base_im,mul_zero,zero_mul,add_zero,coeff_C_mul] using
      scale_seven_norm (d.re.coeff i)
  · intro i
    change ‖(base (C (7 : O))*d).im.coeff i‖ ≤ (1 : ℝ)/7
    simpa only [QuadraticAlgebra.im_mul,base_re,base_im,mul_zero,zero_mul,add_zero,coeff_C_mul] using
      scale_seven_norm (d.im.coeff i)

/-- Evaluate the integral coordinate ring at two series satisfying the
curve equation. No inversion of the denominator is involved here. -/
def evaluateCoordinates {x y : O⟦X⟧}
    (eq : y^2 = aeval x (modelPolynomial O)) : Integral →+* O⟦X⟧ where
  toFun z := aeval x z.re + aeval x z.im*y
  map_zero' := by simp
  map_one' := by
    change aeval x 1 + aeval x 0*y = 1
    simp
  map_add' u v := by simp; ring
  map_mul' u v := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,add_zero,map_add,map_mul]
    linear_combination -(aeval x u.im * aeval x v.im)*eq

@[simp] theorem evaluateCoordinates_base {x y : O⟦X⟧}
    (eq : y^2 = aeval x (modelPolynomial O)) (q : O[X]) :
    evaluateCoordinates eq (base q) = aeval x q := by
  change aeval x q + aeval x 0*y = aeval x q
  simp

/-- After pullback to an integral parameter chart, every coefficient of
the adjusted numerator still has norm at most `1/7`. -/
theorem parameter_numerator_coefficients_small {x y : O⟦X⟧}
    (eq : y^2 = aeval x (modelPolynomial O)) {a b : Integral}
    (assoc : Associated (reduction a) (reduction b)) :
    ∃ c : Oˣ, ∀ i : ℕ,
      ‖PowerSeries.coeff i
        (evaluateCoordinates eq a - PowerSeries.C (c : O)*evaluateCoordinates eq b)‖ ≤ (1 : ℝ)/7 := by
  obtain ⟨c,d,h⟩ := subtract_residue_constant assoc
  have E := congrArg (evaluateCoordinates eq) h
  simp only [map_sub,map_mul,uniformizer,evaluateCoordinates_base,aeval_C,
    PowerSeries.algebraMap_eq] at E
  refine ⟨c,fun i => ?_⟩
  rw [E,PowerSeries.coeff_C_mul]
  exact scale_seven_norm _

#print axioms subtract_residue_constant
#print axioms numerator_coefficients_small
#print axioms parameter_numerator_coefficients_small

end
end MagicSquareCenter.MixedAbelSpecialization

