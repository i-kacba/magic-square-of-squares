import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Arithmetic for the collision cover in Cover.md. -/

open scoped BigOperators

namespace MagicSquareCover

/-- Products and ratios of normalized entries are squares on the root surface. -/
theorem cellMonomial_isSquare {ι : Type*} (s : Finset ι) (r : ι → ℚ) (n : ι → ℤ) :
    IsSquare (∏ i ∈ s, (r i ^ 2) ^ n i) := by
  apply Finset.isSquare_prod
  intro i _
  exact IsSquare.zpow (n i) ((isSquare_iff_exists_sq _).mpr ⟨r i, rfl⟩)

/-- The square center cancels from the valuation parity of the normalized offset. -/
theorem normalizedOffset_valuation_mod_two {p e : ℕ} [Fact p.Prime] {a : ℤ}
    (he : e ≠ 0) (ha : a ≠ 0) :
    padicValRat p ((a : ℚ) / (e : ℚ) ^ 2) % 2 = padicValRat p (a : ℚ) % 2 := by
  have heQ : (e : ℚ) ≠ 0 := by exact_mod_cast he
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  rw [padicValRat.div haQ (pow_ne_zero _ heQ), padicValRat.pow]
  omega

/-- Distinct positive primes give distinct rational labels for the twists. -/
theorem primeTwists_distinct {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) : ¬IsSquare ((p : ℚ) / (q : ℚ)) := by
  have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hqQ : (q : ℚ) ≠ 0 := by exact_mod_cast hq.out.ne_zero
  intro hs
  obtain ⟨z, hz⟩ := hs.exists_sq
  have hv := congrArg (padicValRat p) hz
  rw [padicValRat.div hpQ hqQ, padicValRat.self hp.out.one_lt, padicValRat.of_nat,
    padicValNat_primes hpq, padicValRat.pow] at hv
  omega

#print axioms cellMonomial_isSquare
#print axioms normalizedOffset_valuation_mod_two
#print axioms primeTwists_distinct

end MagicSquareCover
