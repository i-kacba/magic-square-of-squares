import MagicSquareResearch.MixedAbelEndpointResidues
import MagicSquareResearch.MixedAbelGlobalResidue

/-! Compare local logarithms formed with any rational coefficient map. -/
namespace MagicSquareCenter.MixedAbelActualExpansions
open MixedAbelDiskDivisor MixedAbelPolar MixedAbelBoundary
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

local instance : Algebra ℚ FunctionField := ((algebraMap Disk FunctionField).comp rationalScalar).toAlgebra

theorem centeredResidue_eval₂ (f : FunctionField) (W : Series) (N : ℕ)
    (q : ℤ_[7]) (hq : ‖q‖<1) (i : ℚ →+* FunctionField) :
    centeredResidue f W N q hq =
      (localExpansion q hq ((logPartial N).eval₂ i (f-1)*frac (includeSeries W))).coeff (-1) := by
  unfold centeredResidue
  rw [Polynomial.aeval_def]
  apply congrArg (fun j : ℚ →+* FunctionField =>
    (localExpansion q hq ((logPartial N).eval₂ j (f-1)*frac (includeSeries W))).coeff (-1))
  exact RingHom.ext_rat _ _

#print axioms centeredResidue_eval₂
end
end MagicSquareCenter.MixedAbelActualExpansions
