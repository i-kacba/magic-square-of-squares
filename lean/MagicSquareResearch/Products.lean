import MagicSquareResearch.Center

/-! Exact products of the four possible signed sums of complementary coordinates. -/

namespace MagicSquareCenter

def fourFactors (X Y Z : ℤ) := (X+Y+Z)*(X+Y-Z)*(X-Y+Z)*(X-Y-Z)

private theorem fourFactors_expand (X Y Z : ℤ) :
    fourFactors X Y Z = (X^2-Y^2-Z^2)^2 - 4*Y^2*Z^2 := by
  unfold fourFactors
  ring

/-- For an additive triple of offsets, all sign choices are captured by one
factorization over the integers. No primitivity or coprimality is needed. -/
theorem sum_offset_product {m a b X Y Z : ℤ}
    (hx : X^2+a^2=m^2) (hy : Y^2+b^2=m^2) (hz : Z^2+(a+b)^2=m^2) :
    fourFactors X Y Z = m^2 * (4*(a^2+a*b+b^2) - 3*m^2) := by
  rw [fourFactors_expand, show X^2 = m^2-a^2 by linarith,
    show Y^2 = m^2-b^2 by linarith, show Z^2 = m^2-(a+b)^2 by linarith]
  ring

/-- The arithmetic progression of offsets produces a square product. -/
theorem midpoint_offset_product {m a b X Y Z : ℤ}
    (hx : X^2+a^2=m^2) (hy : Y^2+(a+b)^2=m^2) (hz : Z^2+(a-b)^2=m^2) :
    fourFactors (2*X) Y Z = (4*m*b)^2 := by
  rw [fourFactors_expand, mul_pow, show X^2 = m^2-a^2 by linarith,
    show Y^2 = m^2-(a+b)^2 by linarith, show Z^2 = m^2-(a-b)^2 by linarith]
  ring

theorem midpoint_gap {m a b X Y Z : ℤ} (hX : 0 < X) (hb : b ≠ 0)
    (hx : X^2+a^2=m^2) (hy : Y^2+(a+b)^2=m^2) (hz : Z^2+(a-b)^2=m^2) :
    |Y+Z| < 2*X := by
  have heq : (2*X)^2 - (Y+Z)^2 = (Y-Z)^2 + 4*b^2 := by
    linear_combination 4*hx - 2*hy - 2*hz
  have hlt : (Y+Z)^2 < (2*X)^2 := by nlinarith [sq_nonneg (Y-Z),sq_pos_of_ne_zero hb]
  rw [abs_lt]
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ -(Y+Z)-2*X by omega) (show 0 ≤ -(Y+Z)+2*X by omega)]
  · by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ Y+Z-2*X by omega) (show 0 ≤ Y+Z+2*X by omega)]

#print axioms sum_offset_product
#print axioms midpoint_offset_product
#print axioms midpoint_gap

end MagicSquareCenter
