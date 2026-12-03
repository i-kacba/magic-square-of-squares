import MagicSquareResearch.MixedAbelIdenticalFraction

/-! Equality with the disk restriction at the zero and anchor parameters. -/
namespace MagicSquareCenter.MixedAbelIdenticalFraction

open Polynomial MixedAbelDiskDivisor
open MixedAbelSpecialization
open MixedCantorGeometry (Affine)
open MixedCantorLog (LocalPair seed curve)
open MixedAbelKernel
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "L" => FunctionField
local notation "G" => FractionRing Generic
local notation "j" => algebraMap Integral Generic
local notation "i" => algebraMap Generic G
local notation "T" => (PowerSeries.X : Series)

private theorem finite_rational_eval (x : Series) (p : ℚ[X]) :
    algebraMap Disk L (evalIn x p) =
      p.eval₂ (ofScalar.comp (Rat.castHom K)) (ofSeries x) := by
  change algebraMap Disk L (p.eval₂ rationalScalar (includeSeries x)) = _
  rw [hom_eval₂]
  rfl

theorem finite_equation (S : FiniteChart) :
    S.y^2 = aeval S.x (modelPolynomial O) := by
  have E : MixedChabautyDisk.zeroPolynomial O = modelPolynomial O := by
    unfold MixedChabautyDisk.zeroPolynomial modelPolynomial
    simp only [map_ofNat]
    ring
  simpa only [g_eq_zeroPolynomial,E] using S.equation

private theorem finite_model (S : FiniteChart) :
    (ofSeries S.y)^2 = (modelPolynomial K).eval₂ ofScalar (ofSeries S.x) := by
  apply eval_model_of_rational
  rw [←finite_rational_eval,eval_curve,←map_pow,S.equation]
  rfl

private theorem finite_restrict (S : FiniteChart) (param : HasParameter S) (a : Affine) :
    restrictFunction S param (algebraMap Affine (FractionRing Affine) a) =
      evalAt (ofSeries S.x) (ofSeries S.y) (finite_model S) (rationalToGeneric a) := by
  rw [restrictFunction_apply,evalAt_rational]
  have E : restrictFinite S a = evalIn S.x a.re + evalIn S.x a.im * includeSeries S.y := by
    change evalIn S.x a.re*1+evalIn S.x a.im*includeSeries S.y = _
    rw [mul_one]
  rw [E,map_add,map_mul,finite_rational_eval,finite_rational_eval]
  rfl

private theorem finite_eval_integral (S : FiniteChart) (a : Integral) :
    evalAt (ofSeries S.x) (ofSeries S.y) (finite_model S) (j a) =
      ofSeries (evaluateCoordinates (finite_equation S) a) := by
  rw [evalAt_integral,←series_aeval,←series_aeval]
  change _ = ofSeries (aeval S.x a.re+aeval S.x a.im*S.y)
  rw [map_add,map_mul]

private theorem finite_evaluation_injective (S : FiniteChart)
    (xn : PowerSeries.map MixedCantorLog.residue7 S.x ≠
      PowerSeries.C (PowerSeries.map MixedCantorLog.residue7 S.x).constantCoeff) :
    Function.Injective (evalAt (ofSeries S.x) (ofSeries S.y) (finite_model S)) := by
  apply eval_injective
  intro a ha
  rw [finite_eval_integral]
  intro Z
  have A := ofSeries_injective (Z.trans (map_zero ofSeries).symm)
  exact (affine_denominator_nonzero (finite_equation S) xn ha) (by rw [A,map_zero])

/-- Prepared inputs on this finite chart describe the actual rational
restriction in the disk fraction field. -/
theorem finite_prepared_fraction (S : FiniteChart) (param : HasParameter S)
    (xn : PowerSeries.map MixedCantorLog.residue7 S.x ≠
      PowerSeries.C (PowerSeries.map MixedCantorLog.residue7 S.x).constantCoeff)
    {f : FractionRing Affine} {s : Kˣ} {c : Oˣ} {a b d : Integral}
    (repr : rationalFunctionToGeneric f = i (base (C (s : K))) * (i (j a) / i (j b)))
    (input : PreparedAt c (evaluateCoordinates (finite_equation S) a)
      (evaluateCoordinates (finite_equation S) b) (evaluateCoordinates (finite_equation S) d)) :
    PreparedFraction (restrictFunction S param f / ofScalar ((s : K) * ((c : O) : K)) - 1)
      (evaluateCoordinates (finite_equation S) a -
        PowerSeries.C (c : O)*evaluateCoordinates (finite_equation S) b)
      (PowerSeries.C (c : O)*evaluateCoordinates (finite_equation S) b) := by
  apply prepare_same_fraction input
  have E := normalized_pullback _ (finite_evaluation_injective S xn) _
    (finite_restrict S param) repr
  rw [evalAt_base,finite_eval_integral,finite_eval_integral] at E
  exact E

theorem zero_prepared_fraction (t : Series)
    (eq : aeval t (MixedChabautyDisk.zeroPolynomial O)=T^2)
    {f : FractionRing Affine} {s : Kˣ} {c : Oˣ} {a b d : Integral}
    (repr : rationalFunctionToGeneric f = i (base (C (s : K))) * (i (j a) / i (j b)))
    (input : PreparedAt c (evaluateCoordinates (zero_chart_equation eq) a)
      (evaluateCoordinates (zero_chart_equation eq) b) (evaluateCoordinates (zero_chart_equation eq) d)) :
    PreparedFraction (restrictFunction (zeroChart t eq) (zero_param t eq) f /
        ofScalar ((s : K) * ((c : O) : K)) - 1)
      (evaluateCoordinates (zero_chart_equation eq) a -
        PowerSeries.C (c : O)*evaluateCoordinates (zero_chart_equation eq) b)
      (PowerSeries.C (c : O)*evaluateCoordinates (zero_chart_equation eq) b) :=
  finite_prepared_fraction (zeroChart t eq) (zero_param t eq)
    (parameter_nonconstant_of_ordinate (zero_chart_equation eq)) repr input

theorem anchor_prepared_fraction (P : LocalPair seed 32 16 23 14) (ordinary : Bool)
    {f : FractionRing Affine} {s : Kˣ} {c : Oˣ} {a b d : Integral}
    (repr : rationalFunctionToGeneric f = i (base (C (s : K))) * (i (j a) / i (j b)))
    (input : let S := seriesAt (seedCenter P)
      PreparedAt c (evaluateCoordinates (ordinary_anchor_equation S) a)
        (evaluateCoordinates (ordinary_anchor_equation S) b)
        (evaluateCoordinates (ordinary_anchor_equation S) d) ∧
      PreparedAt c (evaluateCoordinates (branch_anchor_equation S) a)
        (evaluateCoordinates (branch_anchor_equation S) b)
        (evaluateCoordinates (branch_anchor_equation S) d)) :
    let S := anchorChart P ordinary
    PreparedFraction (restrictFunction S (anchor_has_parameter P ordinary) f /
        ofScalar ((s : K) * ((c : O) : K)) - 1)
      (evaluateCoordinates (finite_equation S) a -
        PowerSeries.C (c : O)*evaluateCoordinates (finite_equation S) b)
      (PowerSeries.C (c : O)*evaluateCoordinates (finite_equation S) b) := by
  let S := seriesAt (seedCenter P)
  cases ordinary
  · apply finite_prepared_fraction (anchorChart P false) (anchor_has_parameter P false) _ repr input.2
    exact parameter_nonconstant_of_reduced_ordinate (branch_anchor_equation S) (by
      simp [PowerSeries.map_C,PowerSeries.map_X,(seedCenter P).yBranch_mod])
  · apply finite_prepared_fraction (anchorChart P true) (anchor_has_parameter P true) _ repr input.1
    change PowerSeries.map MixedCantorLog.residue7 (PowerSeries.C (seedCenter P).xOrd+T) ≠ _
    intro E
    have H := congrArg (PowerSeries.coeff 1) E
    simp [PowerSeries.coeff_X] at H

#print axioms finite_prepared_fraction
#print axioms zero_prepared_fraction
#print axioms anchor_prepared_fraction

end
end MagicSquareCenter.MixedAbelIdenticalFraction

