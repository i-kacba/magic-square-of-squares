import MagicSquareResearch.Center

/-! Arithmetic for the genus-two quotient of the fixed-slope family.
The geometric and arithmetic consequences are explained in GlobalHeight.md. -/

namespace MagicSquareGlobalHeight

open MagicSquareCenter

def slopeProduct (t x : ℚ) : ℚ :=
  (1 + x) * (1 - x) * (1 + t*x) * (1 - t*x) * (1 + (t+1)*x)

@[simp] theorem slopeProduct_zero (t : ℚ) : slopeProduct t 0 = 1 := by
  simp [slopeProduct]

def slopeCoefficients (t : ℚ) : Fin 5 → ℚ := ![1, -1, t, -t, t+1]

/-- These hypotheses make the five radicands linear with different zeros. -/
theorem slopeCoefficients_regular {t : ℚ}
    (h0 : t ≠ 0) (h1 : t ≠ 1) (hm1 : t ≠ -1) (hm2 : t ≠ -2)
    (hhalf : 2*t ≠ -1) :
    (slopeCoefficients t).Injective ∧ ∀ i, slopeCoefficients t i ≠ 0 := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [slopeCoefficients] at h ⊢ <;> exfalso <;>
      first | linarith | exact h0 (by linarith) | exact h1 (by linarith) |
        exact hm1 (by linarith) | exact hm2 (by linarith) | exact hhalf (by linarith)
  · intro i
    have htp : t + 1 ≠ 0 := fun h => hm1 (by linarith)
    fin_cases i <;> simp [slopeCoefficients, h0, htp]

private theorem normalizedSquare {e : ℕ} {z : ℤ} (hz : PositiveSquare z) :
    IsSquare ((z : ℚ) / (e : ℚ)^2) := by
  obtain ⟨_, n, hn⟩ := hz
  refine (isSquare_iff_exists_sq _).mpr ⟨(n : ℚ) / (e : ℚ), ?_⟩
  rw [hn, div_pow]
  push_cast
  rfl

/-- A centered square with nonzero b supplies a point on the fixed-slope
quotient at t = a/b and x = b/e². -/
theorem centered_slope_product_square {e : ℕ} {a b : ℤ}
    (he : 0 < e) (hb : b ≠ 0)
    (hsq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    IsSquare (slopeProduct ((a : ℚ) / (b : ℚ)) ((b : ℚ) / (e : ℚ)^2)) := by
  let m : ℚ := (e : ℚ)^2
  let A : ℚ := a
  let B : ℚ := b
  change IsSquare (slopeProduct (A / B) (B / m))
  have hm : m ≠ 0 := by
    have he' : (0 : ℚ) < (e : ℚ) := by exact_mod_cast he
    positivity
  have hB : B ≠ 0 := by dsimp [B]; exact_mod_cast hb
  have hcell (i j : Fin 3) : IsSquare
      ((grid ((e : ℤ)^2) a b i j : ℚ) / m) := normalizedSquare (hsq i j)
  have sB : IsSquare ((m + B) / m) := by simpa [m, B, grid] using hcell 0 2
  have snB : IsSquare ((m - B) / m) := by simpa [m, B, grid] using hcell 2 0
  have sA : IsSquare ((m + A) / m) := by simpa [m, A, grid] using hcell 0 0
  have snA : IsSquare ((m - A) / m) := by simpa [m, A, grid] using hcell 2 2
  have sAB : IsSquare ((m + (A + B)) / m) := by
    simpa [m, A, B, grid, add_assoc] using hcell 2 1
  have ht : A / B * (B / m) = A / m := by field_simp [hB, hm]
  have htp : (A / B + 1) * (B / m) = (A + B) / m := by
    field_simp [hB, hm]
  have addRatio (q : ℚ) : 1 + q / m = (m + q) / m := by field_simp [hm]
  have subRatio (q : ℚ) : 1 - q / m = (m - q) / m := by field_simp [hm]
  simpa only [slopeProduct, ht, htp, addRatio, subRatio] using
    (((sB.mul snB).mul sA).mul snA).mul sAB

/-- The ordered cross-ratio of (1, -1; 1/t, -1/t). -/
def markedCrossRatio (t : ℚ) : ℚ :=
  ((1 - 1/t) * (-1 + 1/t)) / ((1 + 1/t) * (-1 - 1/t))

theorem markedCrossRatio_eq {t : ℚ} (ht0 : t ≠ 0) :
    markedCrossRatio t = ((t-1)/(t+1))^2 := by
  have hsum : 1 + 1/t = (t+1)/t := by field_simp [ht0]
  have hdiff : 1 - 1/t = (t-1)/t := by field_simp [ht0]
  have hnegsum : -1 - 1/t = -(1 + 1/t) := by ring
  have hnegdiff : -1 + 1/t = -(1 - 1/t) := by ring
  rw [markedCrossRatio, hnegsum, hnegdiff, hsum, hdiff]
  simp only [mul_neg, neg_div_neg_eq, ← pow_two, ← div_pow, div_div_div_cancel_right₀ ht0]

/-- The marked cross-ratio takes infinitely many values, even for t > 1. -/
theorem markedCrossRatio_strictMonoOn : StrictMonoOn markedCrossRatio (Set.Ioi 1) := by
  intro u hu v hv huv
  change (1 : ℚ) < u at hu
  change (1 : ℚ) < v at hv
  have hupos : 0 < u + 1 := by linarith
  have hvpos : 0 < v + 1 := by linarith
  rw [markedCrossRatio_eq (ne_of_gt (by linarith : 0 < u)),
    markedCrossRatio_eq (ne_of_gt (by linarith : 0 < v))]
  have hlt : (u-1)/(u+1) < (v-1)/(v+1) := by
    apply (div_lt_div_iff₀ hupos hvpos).mpr
    nlinarith only [huv]
  exact pow_lt_pow_left₀ hlt (div_nonneg (by linarith) hupos.le) (by decide)

#print axioms slopeProduct_zero
#print axioms slopeCoefficients_regular
#print axioms centered_slope_product_square
#print axioms markedCrossRatio_eq
#print axioms markedCrossRatio_strictMonoOn

end MagicSquareGlobalHeight
