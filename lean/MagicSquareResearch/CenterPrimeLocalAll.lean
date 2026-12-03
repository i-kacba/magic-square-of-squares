import MagicSquareResearch.CenterPrimeLocal
import MagicSquareResearch.CenterPrimeDirections

/-! Local square-valued models at every center root with sufficiently large split prime factors. -/

namespace MagicSquareCenter.PrimeSlopes

/-- Every center root whose prime factors are split primes at least 29 admits
one positive, distinct, primitive integer magic grid with all four offsets
coprime to the root and all cells square at the root's prime divisors and at 2. -/
theorem exists_local_grid {e : ℕ} (he : 1 < e)
    (hpr : ∀ p ∈ e.primeFactors, p % 4 = 1 ∧ 29 ≤ p) :
    ∃ B : ℕ, LocalGrid e B := by
  refine exists_local_grid_of_directions he hpr ?_
  intro p hp
  let _ : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  obtain ⟨t, h0, hminus, hplus⟩ := exists_unit_direction (hpr p hp).1 (hpr p hp).2
  have square {v : ZMod p} (h : char p v = 1) : IsSquare v ∧ v ≠ 0 :=
    ((char_one_iff v).mp h).symm
  exact ⟨t, square h0, square hminus, square hplus⟩

end MagicSquareCenter.PrimeSlopes
