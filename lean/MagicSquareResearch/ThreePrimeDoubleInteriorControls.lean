import MagicSquareResearch.ThreePrimeDoubleInteriorCore

namespace ThreePrimeResidual.DoubleInterior

/-- At one modulus a genuine one-sided restriction can hold for distinct
split prime norms while the reverse restriction fails. -/
theorem one_direction_control :
    Nat.Prime 5 ∧ Nat.Prime 641 ∧ normZ (⟨2,1⟩:G)=5 ∧ normZ (⟨25,4⟩:G)=641 ∧
    CornerRestriction 5 (⟨25,4⟩:G) ∧ ¬ CornerRestriction 641 (⟨2,1⟩:G) := by
  unfold CornerRestriction
  decide +kernel

/-- Closeness and the two order-sixteen residue classes do admit distinct
prime norms. The factored coordinate divisibility is stronger. -/
theorem coarse_bounds_control :
    Nat.Prime 97 ∧ Nat.Prime 113 ∧ normZ (⟨9,4⟩:G)=97 ∧ normZ (⟨8,7⟩:G)=113 ∧
    97 % 16 = 1 ∧ 113 % 16 = 1 ∧ 97^4 ≤ 2*113^4 ∧ 113^4 ≤ 2*97^4 ∧
    ¬ ((↑(113^2 : ℕ):ℤ) ∣ ((⟨9,4⟩:G)^8).re) := by
  decide +kernel

/-- Reducing only at the prime can admit a spurious real-branch candidate. -/
theorem prime_not_prime_square_control :
    (17:ℤ) ∣ ((⟨2,1⟩:G)^8).re ∧
    ¬ ((↑(17^2 : ℕ):ℤ) ∣ ((⟨2,1⟩:G)^8).re) := by
  decide +kernel

#print axioms one_direction_control
#print axioms coarse_bounds_control
#print axioms prime_not_prime_square_control
end ThreePrimeResidual.DoubleInterior

