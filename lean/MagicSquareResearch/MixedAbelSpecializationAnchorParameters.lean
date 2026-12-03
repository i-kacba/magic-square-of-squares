import MagicSquareResearch.MixedAbelSpecializationDenominator
import MagicSquareResearch.MixedAbelKernelSeries

/-! Primitive denominators in the two parameter charts used by the anchor. -/
namespace MagicSquareCenter.MixedAbelSpecialization

open Polynomial MixedCantorLog MixedAbelKernel
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "redSeries" => PowerSeries.map residue7
local notation "T" => (PowerSeries.X : O⟦X⟧)

private theorem g_eq_model : g=modelPolynomial O := by
  unfold g modelPolynomial
  simp only [poly,map_zero,map_one,map_ofNat,map_neg]
  ring

theorem ordinary_anchor_equation {P : DiskPair} (S : SeriesAt P) :
    S.yOrd^2=aeval (PowerSeries.C P.xOrd+T) (modelPolynomial O) := by
  simpa only [g_eq_model] using S.ordEquation

theorem branch_anchor_equation {P : DiskPair} (S : SeriesAt P) :
    (PowerSeries.C P.yBranch+T)^2=aeval S.xBranch (modelPolynomial O) := by
  simpa only [g_eq_model] using S.branchEquation

theorem ordinary_anchor_denominator_nonzero {P : DiskPair} (S : SeriesAt P)
    {b : Integral} (hb : reduction b≠0) :
    (evaluateCoordinates (ordinary_anchor_equation S) b).map (IsLocalRing.residue O)≠0 := by
  apply affine_denominator_nonzero (ordinary_anchor_equation S) _ hb
  intro E
  have H := congrArg (PowerSeries.coeff 1) E
  simp [PowerSeries.coeff_X] at H

theorem branch_anchor_denominator_nonzero {P : DiskPair} (S : SeriesAt P)
    {b : Integral} (hb : reduction b≠0) :
    (evaluateCoordinates (branch_anchor_equation S) b).map (IsLocalRing.residue O)≠0 := by
  apply affine_denominator_nonzero (branch_anchor_equation S) _ hb
  refine parameter_nonconstant_of_reduced_ordinate (branch_anchor_equation S) ?_
  simp [PowerSeries.map_C,PowerSeries.map_X,P.yBranch_mod]

#print axioms ordinary_anchor_denominator_nonzero
#print axioms branch_anchor_denominator_nonzero

end
end MagicSquareCenter.MixedAbelSpecialization

