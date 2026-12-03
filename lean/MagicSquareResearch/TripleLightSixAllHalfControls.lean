import MagicSquareResearch.TripleLightSixAllHalfEdge

/-! Closed arithmetic controls for the heavy-edge conditions. -/
namespace MagicSquareCenter.TripleLightSixAllHalf

open ThreePrimeResidual GlobalQuartet
open ThreePrimeResidual.SharedEdge (SkewPrime)

theorem quartic_control : 17 % 8 = 1 ∧ (2 : ZMod 17)^8=1 ∧ ¬SkewPrime 17 := by
  unfold SkewPrime
  decide +kernel

theorem eighth_control : 113 % 16 = 1 ∧ (2 : ZMod 113)^28=1 ∧ ¬SkewPrime 113 := by
  unfold SkewPrime
  decide +kernel

private def P : G := ⟨8,3⟩
private def Q : G := ⟨8,5⟩
private def R : G := ⟨13,8⟩

/-- Three distinct prime norms pass all factor-two residue tests and the
corner-pair bound. Their actual light projections cannot form an edge. -/
theorem residue_tests_insufficient :
    normZ P=73 ∧ normZ Q=89 ∧ normZ R=233 ∧ Nat.Prime 73 ∧ Nat.Prime 89 ∧ Nat.Prime 233 ∧
    SkewPrime 73 ∧ SkewPrime 89 ∧ SkewPrime 233 ∧ (73:ℤ)*89 ≤ 233^2 ∧
    ∀ s t u : Bool,
      signInt s * offset (lightWord P Q R) + signInt t * offset (lightWord Q P R) ≠
        signInt u * offset (lightWord R P Q) := by
  refine ⟨by decide,by decide,by decide,by norm_num,by norm_num,by norm_num,?_,?_,?_,by norm_num,?_⟩
  · unfold SkewPrime
    decide +kernel
  · unfold SkewPrime
    decide +kernel
  · unfold SkewPrime
    decide +kernel
  · intro s t u
    cases s <;> cases t <;> cases u <;> decide +kernel

#print axioms quartic_control
#print axioms eighth_control
#print axioms residue_tests_insufficient

end MagicSquareCenter.TripleLightSixAllHalf

