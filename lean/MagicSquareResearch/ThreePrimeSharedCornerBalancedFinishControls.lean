import MagicSquareResearch.ThreePrimeSharedCornerBalancedPatterns

/-! Independent arithmetic controls for the signs and the two projections. -/
namespace ThreePrimeResidual.SharedCornerBalanced.Finish
open MagicSquareCenter

/-- At the same retained edge, the corner and edge can have opposite signs
with respect to the same reference corner. -/
theorem physical_sign_control :
    directions 1 24 2=25 ∧
    (directions 1 24 1:ZMod 25)=-(directions 1 24 0:ZMod 25) ∧
    (directions 1 24 3:ZMod 25)=2*(directions 1 24 0:ZMod 25) ∧
    (directions 1 24 3:ZMod 25)≠ -(2*(directions 1 24 0:ZMod 25)) := by
  decide +kernel

private def eval289 : G →+* ZMod 289 := Zsqrtd.lift ⟨38,by decide +kernel⟩
private def sampleT : G := ⟨-22,-7⟩
private def sampleD : G := ⟨1,578⟩

/-- A residue-only control for the two differently signed comparisons.
The complementary block retains the signed factor two after cancellation. -/
theorem coupled_residue_control :
    -eval289 (star sampleD)^2= -eval289 sampleD^2 ∧
    eval289 (star (sampleT*sampleD))^2=2*eval289 (sampleT*sampleD)^2 ∧
    eval289 (star sampleT)^2=2*eval289 sampleT^2 ∧
    eval289 (star sampleT)^2≠ -(2*eval289 sampleT^2) := by
  decide +kernel

#print axioms physical_sign_control
#print axioms coupled_residue_control
end ThreePrimeResidual.SharedCornerBalanced.Finish

