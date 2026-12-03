import MagicSquareResearch.MixedPairResultant

/-! Effective bounds for the mixed placement with a fixed phase denominator. -/
namespace MagicSquareCenter.SquarefreeDoublePair

private theorem cubic_bounds {r : ℚ} (lo : -1≤r) (hi : r≤1) :
    0 < 1+(12+8*r)*(1-r^2) ∧ 1+(12+8*r)*(1-r^2) ≤ 15 ∧
    0 < 1+(12+16*r)*(1-r^2) ∧ 1+(12+16*r)*(1-r^2) ≤ 17 := by
  have g : 0≤1-r^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0≤1+r by linarith)]
  have l : 0<1+(12+8*r)*(1-r^2) := by
    linarith only [mul_nonneg (show 0≤12+8*r by linarith only [lo]) g]
  have h : 0<1+(12+16*r)*(1-r^2) := by
    by_cases c : 0≤3+4*r
    · nlinarith only [mul_nonneg c g]
    · have neg : 0≤ -(3+4*r) := by linarith
      nlinarith only [mul_nonneg neg (sq_nonneg (1+r)),sq_nonneg (r+7/8)]
  by_cases z : r≤0
  · have s := mul_nonneg (neg_nonneg.mpr z) g
    exact ⟨l,by nlinarith only [s,sq_nonneg r],h,by nlinarith only [s,sq_nonneg r]⟩
  have pos := le_of_lt (lt_of_not_ge z)
  refine ⟨l,?_,h,?_⟩
  · nlinarith only [sq_nonneg (r-1/3),pow_nonneg pos 3]
  · by_cases c : r≤1/4
    · nlinarith only [c,sq_nonneg r,pow_nonneg pos 3]
    · nlinarith only [sq_nonneg (1-2*r),mul_nonneg (sq_nonneg r) (show 0≤4*r-1 by linarith)]

/-- Both integer cubics have the same strict sign on the real circle.
Their product is bounded in terms of the reduced denominator alone. -/
theorem mixed_resultant_range {r t : ℚ} (circle : r^2+t^2=1) :
    let v := mixedLeftCubic r.num (r.den:ℤ)*mixedRightCubic r.num (r.den:ℤ)
    0<v ∧ v≤255*(r.den:ℤ)^6 := by
  have lo : -1≤r := by nlinarith only [circle,sq_nonneg t,sq_nonneg (1+r)]
  have hi : r≤1 := by nlinarith only [circle,sq_nonneg t,sq_nonneg (1-r)]
  obtain ⟨lp,lu,rp,ru⟩ := cubic_bounds lo hi
  have hr : r*(r.den:ℚ)=(r.num:ℚ) := by
    nth_rw 1 [←r.num_div_den]
    exact div_mul_cancel₀ _ (by exact_mod_cast r.den_ne_zero)
  let A := 1+(12+8*r)*(1-r^2)
  let B := 1+(12+16*r)*(1-r^2)
  have eq : mixedLeftCubic (r.num:ℚ) (r.den:ℚ)*mixedRightCubic (r.num:ℚ) (r.den:ℚ)
      = A*B*(r.den:ℚ)^6 := by
    dsimp [mixedLeftCubic,mixedRightCubic,A,B]
    rw [←hr]
    ring
  have den : (0:ℚ)<r.den := by exact_mod_cast r.den_pos
  have low := mul_pos (mul_pos lp rp) (pow_pos den 6)
  have high := mul_le_mul_of_nonneg_right (mul_le_mul lu ru rp.le (by norm_num)) (pow_nonneg den.le 6)
  change 0<A*B*(r.den:ℚ)^6 at low
  change A*B*(r.den:ℚ)^6≤15*17*(r.den:ℚ)^6 at high
  rw [←eq] at low high
  dsimp only [mixedLeftCubic,mixedRightCubic] at low high ⊢
  norm_num only [show (15:ℚ)*17=255 by norm_num] at high
  exact_mod_cast And.intro low high

/-- An integral divisor supported on full primes has bounded fourth power. -/
theorem mixed_full_divisor_bound {e : ℕ} (he : e≠0) {a b : ℤ}
    (P : PairData ((a:ℚ)/(e:ℚ)^2) ((a:ℚ)/(e:ℚ)^2+(b:ℚ)/(e:ℚ)^2)
      ((b:ℚ)/(e:ℚ)^2) ((a:ℚ)/(e:ℚ)^2-(b:ℚ)/(e:ℚ)^2))
    (pos : P.s=2*P.r^2-1) {k : ℕ} (ke : k∣e)
    (regular : ∀ p : ℕ, p.Prime → p∣k → p≠2 ∧ ¬(p:ℤ)∣a ∧ ¬(p:ℤ)∣b ∧ ¬(p:ℤ)∣a+b) :
    k^4≤255*P.r.den^6 := by
  obtain ⟨_,dvd⟩ := mixed_full_divisor_resultant he P pos ke regular
  obtain ⟨positive,bound⟩ := mixed_resultant_range P.circle
  exact_mod_cast (Int.le_of_dvd positive dvd).trans bound

#print axioms mixed_resultant_range
#print axioms mixed_full_divisor_bound
end MagicSquareCenter.SquarefreeDoublePair
