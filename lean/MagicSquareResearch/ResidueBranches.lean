import MagicSquareResearch.Primitive
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Quadratic-residue restrictions on primes dividing a primitive center root.
See Schwarz, “Prime divisors of a primitive center” (§2) and
“The modulo-8 refinement” (§10):
https://github.com/uwe-schwarz/magic-squares-of-squares/blob/main/research/prime-support/block-balance.md
-/

namespace MagicSquareCenter

private theorem intCast_isSquare {p : ℕ} {z : ℤ} (hz : PositiveSquare z) :
    IsSquare (z : ZMod p) := by
  obtain ⟨_, n, hn⟩ := hz
  refine (isSquare_iff_exists_sq _).mpr ⟨(n : ZMod p), ?_⟩
  simpa only [Int.cast_pow, Int.cast_natCast] using
    congrArg (fun t : ℤ => (t : ZMod p)) hn

private theorem grid_square_residues {p e : ℕ} {a b : ℤ}
    (hpe : p ∣ e)
    (hsq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    IsSquare (a : ZMod p) ∧ IsSquare (-(a : ZMod p)) ∧
    IsSquare (b : ZMod p) ∧ IsSquare (-(b : ZMod p)) ∧
    IsSquare ((a : ZMod p) + (b : ZMod p)) ∧ IsSquare ((a : ZMod p) - (b : ZMod p)) := by
  have he : (e : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff e p).mpr hpe
  have cell (i j : Fin 3) : IsSquare ((grid ((e : ℤ)^2) a b i j : ℤ) : ZMod p) :=
    intCast_isSquare (hsq i j)
  exact ⟨by simpa [grid, he] using cell 0 0, by simpa [grid, he] using cell 2 2,
    by simpa [grid, he] using cell 0 2, by simpa [grid, he] using cell 2 0,
    by simpa [grid, he] using cell 2 1, by simpa [grid, he] using cell 1 2⟩

private theorem center_prime_ne_two {p e : ℕ} {a b : ℤ}
    (hpe : p ∣ e)
    (hprim : Primitive (grid ((e : ℤ)^2) a b))
    (hsq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) : p ≠ 2 := by
  rintro rfl
  have he := Nat.odd_iff.mp (primitive_center_odd hprim hsq)
  omega

private theorem neg_one_square_of_signed_pair {p : ℕ} [Fact p.Prime] {x : ZMod p}
    (hx : x ≠ 0) (hs : IsSquare x) (hneg : IsSquare (-x)) :
    IsSquare (-1 : ZMod p) := by
  simpa [neg_div, hx] using hneg.div hs

/-- Every prime divisor of the center root of a primitive centered square
is congruent to 1 modulo 4. -/
theorem primitive_center_prime_mod_four {p e : ℕ} {a b : ℤ}
    (hp : p.Prime) (hpe : p ∣ e)
    (hprim : Primitive (grid ((e : ℤ)^2) a b))
    (hsq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    p % 4 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnot := primitive_center_prime_not_dvd_both_offsets hprim hp hpe
  obtain ⟨ha, hna, hb, hnb, _, _⟩ := grid_square_residues hpe hsq
  have hneg : IsSquare (-1 : ZMod p) := by
    by_cases hz : (a : ZMod p) = 0
    · have hbn : (b : ZMod p) ≠ 0 := by
        intro hzb
        exact hnot ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz,
          (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hzb⟩
      exact neg_one_square_of_signed_pair hbn hb hnb
    · exact neg_one_square_of_signed_pair hz ha hna
  have hp4 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hneg
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (center_prime_ne_two hpe hprim hsq))
  omega

/-- If a prime divisor of the center root divides either edge offset, it is
congruent to 1 modulo 8. -/
theorem primitive_center_edge_prime_mod_eight {p e : ℕ} {a b : ℤ}
    (hp : p.Prime) (hpe : p ∣ e)
    (hprim : Primitive (grid ((e : ℤ)^2) a b))
    (hsq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (hedge : (p : ℤ) ∣ a + b ∨ (p : ℤ) ∣ a - b) :
    p % 8 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hnot := primitive_center_prime_not_dvd_both_offsets hprim hp hpe
  have hedge_mod : (a : ZMod p) + (b : ZMod p) = 0 ∨ (a : ZMod p) - (b : ZMod p) = 0 := by
    rcases hedge with h | h
    · exact Or.inl (by simpa only [Int.cast_add] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd (a + b) p).mpr h)
    · exact Or.inr (by simpa only [Int.cast_sub] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) p).mpr h)
  have han : (a : ZMod p) ≠ 0 := by
    intro hz
    have hb0 : (b : ZMod p) = 0 := by
      rcases hedge_mod with h | h <;> simpa [hz] using h
    exact hnot ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hz,
      (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb0⟩
  obtain ⟨ha, _, _, _, hsum, hdiff⟩ := grid_square_residues hpe hsq
  have hdouble : IsSquare (2 * (a : ZMod p)) := by
    rcases hedge_mod with h | h
    · have hval : 2 * (a : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
        linear_combination h
      rwa [hval]
    · have hval : 2 * (a : ZMod p) = (a : ZMod p) + (b : ZMod p) := by
        linear_combination h
      rwa [hval]
  have hsq_two : IsSquare (2 : ZMod p) := by
    simpa only [mul_div_cancel_right₀ _ han] using hdouble.div ha
  have hp4 := primitive_center_prime_mod_four hp hpe hprim hsq
  rcases (ZMod.exists_sq_eq_two_iff (p := p) (center_prime_ne_two hpe hprim hsq)).mp hsq_two with h | h
  · exact h
  · omega

#print axioms primitive_center_prime_mod_four
#print axioms primitive_center_edge_prime_mod_eight

end MagicSquareCenter
