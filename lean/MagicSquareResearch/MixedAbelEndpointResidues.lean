import MagicSquareResearch.MixedAbelActualExpansions
import MagicSquareResearch.MixedAbelFiniteLogResidues

/-! The two centered residues of a represented finite logarithm on one disk. -/
namespace MagicSquareCenter.MixedAbelActualExpansions
open MixedAbelDiskDivisor (Disk FunctionField frac includeSeries)
open MixedAbelPolar (localExpansion finite_log_residue_on_disk)
open MixedAbelBoundary (logPartial)
open scoped PowerSeries LaurentSeries Classical
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FunctionField
local instance : Algebra ℚ F := ((algebraMap Disk F).comp MixedAbelDiskDivisor.rationalScalar).toAlgebra

def centeredResidue (f : F) (W : O⟦X⟧) (N : ℕ) (p : O) (hp : ‖p‖<1) : K :=
  (localExpansion p hp (Polynomial.aeval (f-1) (logPartial N)*frac (includeSeries W))).coeff (-1)

/-- For distinct center and endpoint the sum is literally the two residues. -/
theorem ActualExpansion.residue_at_endpoints {f : F} {W : O⟦X⟧} {m : ℤ} {q : K}
    (E : ActualExpansion f W m q) (N : ℕ) (qn : q≠0) :
    E.expansion.residue N =
      centeredResidue f W N 0 (by simp) +
      centeredResidue f W N E.integralParameter (E.surrounds.trans E.radius_lt_one) := by
  have hn : E.integralParameter≠0 := by
    intro z
    apply qn
    rw [←E.parameter_eq,z,PadicInt.coe_zero]
  have small : ‖E.integralParameter‖<E.radius.val := E.surrounds
  have eq := finite_log_residue_on_disk E.unit E.integralParameter small m f E.increment E.rep E.factorization W N
  rw [E.residue_eq N,eq]
  simp [centeredResidue,hn.symm,small.trans E.radius_lt_one]

#print axioms ActualExpansion.residue_at_endpoints
end
end MagicSquareCenter.MixedAbelActualExpansions
