import MagicSquareResearch.ThreePrimeSharedEdgeCore

/-! Exact controls for split reduction and cancellation at a prime square. -/
namespace ThreePrimeResidual.SharedEdge

private def f : G →+* ZMod (73^2) := Zsqrtd.lift ⟨776,by decide +kernel⟩
private def red : ZMod (73^2) →+* ZMod 73 :=
  ZMod.castHom (by decide : 73∣73^2) (ZMod 73)
private def base : G := ⟨8,3⟩

/-- This is the component that kills the square of the generator of norm 73. -/
def control_component : Component 73 base :=
  ⟨f,by decide +kernel,IsUnit.of_mul_eq_one (f (star base))⁻¹ (by decide +kernel)⟩

set_option maxRecDepth 8192 in
/-- Norm 17 passes the split comparison modulo 73 and fails at its square.
A different prime norm satisfies the exact one-sided comparison at 73². -/
theorem skew_lift_control :
    Nat.Prime 73 ∧ Nat.Prime 17 ∧ Nat.Prime 15277 ∧
    normZ base=73 ∧ normZ (⟨1,4⟩:G)=17 ∧ normZ (⟨74,99⟩:G)=15277 ∧
    Skew (red.comp f) (⟨1,4⟩:G) ∧ ¬Skew f (⟨1,4⟩:G) ∧
    Skew f (⟨74,99⟩:G) := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_⟩
  unfold Skew PM
  decide +kernel

/-- One modulo eight alone does not ensure the required power residue. -/
theorem skew_residue_control : 17%8=1 ∧ ¬SkewPrime 17 := by
  unfold SkewPrime
  decide +kernel

/-- The inactive split factor is nonzero and cannot be canceled. -/
theorem nilpotent_control : f base * f base = f base * 0 ∧ f base≠0 := by
  decide +kernel

#print axioms control_component
#print axioms skew_lift_control
#print axioms skew_residue_control
#print axioms nilpotent_control
end ThreePrimeResidual.SharedEdge

