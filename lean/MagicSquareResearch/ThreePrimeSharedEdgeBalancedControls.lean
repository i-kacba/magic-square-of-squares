import MagicSquareResearch.ThreePrimeSharedEdgeBalancedLocal

/-! Arithmetic controls for the signs and the dyadic obstruction. -/
namespace ThreePrimeResidual.SharedEdge
open MagicSquareCenter

/-- At the same shared edge, removing a corner gives two signed unit
coefficients. Removing the other edge gives a coefficient of two at
the shared edge. -/
theorem balanced_sign_control :
    directions 25 3 0=25 ∧
    (directions 25 3 2:ZMod 25)=(directions 25 3 1:ZMod 25) ∧
    (directions 25 3 3:ZMod 25)=-(directions 25 3 1:ZMod 25) ∧
    directions 3 (-22) 3=25 ∧
    (directions 3 (-22) 2:ZMod 25)=2*(directions 3 (-22) 0:ZMod 25) ∧
    (directions 3 (-22) 1:ZMod 25)=(directions 3 (-22) 0:ZMod 25) := by
  decide +kernel

/-- The earlier residue classes for the two prime norms do not imply
the matching divisibility of the fourth-power coordinates. -/
theorem dyadic_difference_control :
    Nat.Prime 17 ∧ Nat.Prime 73 ∧ 17%8=1 ∧ 73%8=1 ∧
    normZ (⟨4,1⟩:G)=17 ∧ normZ (⟨8,3⟩:G)=73 ∧
    (16:ℤ) ∣ ((⟨4,1⟩:G)^4).im ∧ ¬(32:ℤ)∣((⟨4,1⟩:G)^4).im ∧
    (32:ℤ) ∣ ((⟨8,3⟩:G)^4).im := by
  refine ⟨by norm_num,by norm_num,?_⟩
  decide +kernel

#print axioms balanced_sign_control
#print axioms dyadic_difference_control
end ThreePrimeResidual.SharedEdge

