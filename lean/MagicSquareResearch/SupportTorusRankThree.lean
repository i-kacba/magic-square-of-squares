import MagicSquareResearch.SupportTorusRank

/-! Symbolic arithmetic for the rank-three relation test. -/

namespace MagicSquareSupportTorus

/-- The two Taylor series for the sum and difference angles have independent
cubic and quintic coefficients for every nonnegative reciprocal parameter. -/
theorem rank_three_taylor_det (q : ℚ) :
    let a := -9*q
    let b := 54*q^2 - 183*q/4
    (a+6)*(b-5*a/2-17/4) - (a-3)*(b+7*a/2+83/2) = 99+81*q/2 := by
  dsimp
  ring

/-- The gap product and the height inequality from three corner-exception
blocks give a uniform bound without taking real powers. -/
theorem three_corner_blocks_bound {e D : ℚ} (he : 0 < e)
    (hgap : e^6 ≤ D^11) (hheight : D^4 < 8*e^2) : e^2 < (2 : ℚ)^33 := by
  have h1 := pow_le_pow_left₀ (show 0 ≤ e^6 by positivity) hgap 4
  have h2 := pow_lt_pow_left₀ hheight (show 0 ≤ D^4 by positivity) (by decide : (11 : ℕ) ≠ 0)
  have h3 : e^2 * e^22 < (2 : ℚ)^33 * e^22 := by
    calc
      _ = (e^6)^4 := by ring
      _ ≤ (D^11)^4 := h1
      _ = (D^4)^11 := by ring
      _ < (8*e^2)^11 := h2
      _ = _ := by ring
  by_contra! h
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h (by positivity))) h3

/-- Multiplying all four real quotients for the corner-exception relation
recovers the squared exceptional offset. -/
theorem four_corner_quotient_product {M a b X C D : ℚ}
    (hX : X^2 = M^2-a^2) (hC : C^2 = M^2-(a+b)^2)
    (hD : D^2 = M^2-(a-b)^2) :
    ((2*X-C-D)/2)*((2*X-C+D)/2)*((2*X+C-D)/2)*((2*X+C+D)/2) = M^2*b^2 := by
  have hsum : C^2 + D^2 = 2*X^2 - 2*b^2 := by nlinarith only [hX, hC, hD]
  have hprod : C^2*D^2 = (X^2-b^2)^2 - 4*a^2*b^2 := by
    rw [hX, hC, hD]
    ring
  calc
    _ = ((4*X^2-(C^2+D^2))^2 - 4*(C^2*D^2))/16 := by ring
    _ = _ := by rw [hsum, hprod, hX]; ring

#print axioms four_corner_quotient_product
#print axioms rank_three_taylor_det
#print axioms three_corner_blocks_bound

end MagicSquareSupportTorus
