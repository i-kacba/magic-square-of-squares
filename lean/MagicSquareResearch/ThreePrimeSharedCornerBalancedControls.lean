import MagicSquareResearch.ThreePrimeSharedCornerBalancedCore

/-! Exact controls for the signs and the rational balanced factor. -/
namespace ThreePrimeResidual.SharedCornerBalanced

private def mixedCoordinate : G := ⟨25,6⟩

/-- Different local signs can give prime-square divisibility at both primes
without product-square divisibility of either coordinate. -/
theorem joint_sign_control :
    Nat.Prime 661 ∧ normZ mixedCoordinate=661 ∧
    (289:ℤ)∣(mixedCoordinate^4).re ∧ (25:ℤ)∣(mixedCoordinate^4).im ∧
    ¬ ((7225:ℤ)∣(mixedCoordinate^4).re ∨ (7225:ℤ)∣(mixedCoordinate^4).im) := by
  refine ⟨by norm_num,?_⟩
  decide +kernel

private def eval25 : G →+* ZMod 25 := Zsqrtd.lift ⟨18,by decide +kernel⟩

/-- In a squared projection the balanced block of norm 641 contributes
the square of the norm. Replacing it by the fourth power changes the residue. -/
theorem balanced_coefficient_control :
    Nat.Prime 641 ∧ normZ (⟨25,4⟩:G)=641 ∧
    eval25 ((⟨25,4⟩:G)^4)=(641:ZMod 25)^2 ∧
    eval25 ((⟨25,4⟩:G)^4)≠(641:ZMod 25)^4 := by
  refine ⟨by norm_num,?_⟩
  decide +kernel

#print axioms joint_sign_control
#print axioms balanced_coefficient_control
end ThreePrimeResidual.SharedCornerBalanced

