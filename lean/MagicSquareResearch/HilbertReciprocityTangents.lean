import MagicSquareResearch.Rank5544BridgePairing
import MagicSquareResearch.HilbertReciprocity

/-! Hilbert reciprocity applied to the tangent symbols of the two Cassels
generators. Over any finite set of primes containing the eleven bad primes and
every prime divisor of the tangent values, the finite local products equal the
product of the real factors: 1 for the forward order and −1 for the reverse
order. -/

namespace MagicSquareRank5544

open MagicSquareCorner5544

private theorem coeff_support :
    ∀ r : Bool, ∀ i : Fin 3, triple r i ≠ 0 ∧ (triple r i).natAbs ∣ bad.prod ^ 16 := by
  decide +kernel

private theorem mem_bad_of_dvd {p : ℕ} (hp : p.Prime) {k : ℤ}
    (hk : k.natAbs ∣ bad.prod ^ 16) (hd : p ∣ k.natAbs) : p ∈ bad :=
  mem_list_primes_of_dvd_prod hp.prime
    (fun q hq => ((by decide +kernel : ∀ q ∈ bad, Nat.Prime q) q hq).prime)
    (hp.dvd_of_dvd_pow (hd.trans hk))

/-- Reciprocity for one nonzero tangent value against its partner coefficient. -/
theorem tangent_reciprocity (r : Bool) {t : ℤ} {z : Fin 3 → ℤ} (i : Fin 3)
    (hL : tangent r t z i ≠ 0) (S : Finset ℕ) (hbad : ∀ p ∈ bad, p ∈ S)
    (hS : ∀ p : ℕ, p.Prime → p ∣ (tangent r t z i).natAbs → p ∈ S)
    (hprime : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, hilbertFormula p (tangent r t z i) (triple (!r) i) =
      if tangent r t z i < 0 ∧ triple (!r) i < 0 then -1 else 1 := by
  obtain ⟨hk0, hk⟩ := coeff_support (!r) i
  refine hilbert_reciprocity _ _ hL hk0 S (hbad 2 (by decide)) (fun p hp hd => ?_) hprime
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · exact hS p hp h
  · exact hbad p (mem_bad_of_dvd hp hk h)

/-- The finite product of `localProduct` equals the product of the three real factors. -/
theorem localProduct_reciprocity (r : Bool) {t : ℤ} {z : Fin 3 → ℤ}
    (hL : ∀ i, tangent r t z i ≠ 0) (S : Finset ℕ) (hbad : ∀ p ∈ bad, p ∈ S)
    (hS : ∀ p : ℕ, p.Prime → ∀ i, p ∣ (tangent r t z i).natAbs → p ∈ S)
    (hprime : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, localProduct r p t z =
      ∏ i : Fin 3, (if tangent r t z i < 0 ∧ triple (!r) i < 0 then (-1 : ℤ) else 1) := by
  unfold localProduct
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun i _ =>
    tangent_reciprocity r i (hL i) S hbad (fun p hp hd => hS p hp i hd) hprime

/-- Forward order: all partner coefficients of `classB` are positive, so the finite
product over every admissible set of primes is 1. -/
theorem forward_global_product {t : ℤ} {z : Fin 3 → ℤ} (ht : t ≠ 0)
    (h : coverEquations classA (t ^ 2) z) (S : Finset ℕ) (hbad : ∀ p ∈ bad, p ∈ S)
    (hS : ∀ p : ℕ, p.Prime → ∀ i, p ∣ (tangent false t z i).natAbs → p ∈ S)
    (hprime : ∀ p ∈ S, p.Prime) : ∏ p ∈ S, localProduct false p t z = 1 := by
  rw [localProduct_reciprocity false (tangent_nonzero (r := false) ht h) S hbad hS hprime]
  apply Finset.prod_eq_one
  intro i _
  have pos : 0 < triple true i := by fin_cases i <;> decide
  exact if_neg fun hc => absurd hc.2 (not_lt.mpr pos.le)

/-- Reverse order: the second and third tangents have opposite signs against the
negative coefficients of `classA`, so the finite product is −1. -/
theorem reverse_global_product {t : ℤ} {z : Fin 3 → ℤ} (ht : t ≠ 0)
    (h : coverEquations classB (t ^ 2) z) (S : Finset ℕ) (hbad : ∀ p ∈ bad, p ∈ S)
    (hS : ∀ p : ℕ, p.Prime → ∀ i, p ∣ (tangent true t z i).natAbs → p ∈ S)
    (hprime : ∀ p ∈ S, p.Prime) : ∏ p ∈ S, localProduct true p t z = -1 := by
  have hL := tangent_nonzero (r := true) ht h
  rw [localProduct_reciprocity true hL S hbad hS hprime, Fin.prod_univ_three]
  have hs := reverse_real_sign h (hL 1) (hL 2)
  have c0 : ¬ (triple false 0 < 0) := by decide
  have c1 : triple false 1 < 0 := by decide
  have c2 : triple false 2 < 0 := by decide
  simp only [Bool.not_true, c0, c1, c2, and_false, and_true, if_false, one_mul]
  rcases mul_neg_iff.mp hs with ⟨a, b⟩ | ⟨a, b⟩
  · rw [if_neg (not_lt.mpr a.le), if_pos b]; norm_num
  · rw [if_pos a, if_neg (not_lt.mpr b.le)]; norm_num

#print axioms tangent_reciprocity
#print axioms localProduct_reciprocity
#print axioms forward_global_product
#print axioms reverse_global_product

end MagicSquareRank5544
