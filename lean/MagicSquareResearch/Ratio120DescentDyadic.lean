import MagicSquareResearch.Secant35Dyadic

/-! A dyadic measure on the split component of the fixed-offset curve. -/
namespace MagicSquares.Witness.OffsetRatio.Fixed120

def Split (x : ℚ) : Prop :=
  28561 < x ∧ IsSquare x ∧ IsSquare (x-14400) ∧ IsSquare (x-28561)

def Dup (x : ℚ) : ℚ :=
  (x^2-14400*28561)^2 / (4*x*(x-14400)*(x-28561))

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "v₂" => padicValRat 2

def Depth (x : ℚ) : ℕ := (v₂ (x-28561)).natAbs

private theorem v_four : v₂ 4 = 2 := by decide +kernel
private theorem v_even : v₂ 14400 = 6 := by decide +kernel
private theorem v_top : v₂ 28561 = 0 := by decide +kernel
private theorem v_prod : v₂ (14400*28561) = 6 := by decide +kernel
private theorem v_top_product : v₂ (20111^2) = 0 := by decide +kernel

/-- Translating the duplication formula to the top root. -/
theorem dup_sub_top {x : ℚ} (hx : x ≠ 0) (ha : x-14400 ≠ 0) (hb : x-28561 ≠ 0) :
    Dup x - 28561 = ((x-28561)^2-20111^2)^2 / (4*x*(x-14400)*(x-28561)) := by
  unfold Dup
  field_simp [hx, ha, hb]
  ring

/-- A nonzero residual coordinate and its reciprocal with odd-square numerator
have the same absolute dyadic valuation. -/
theorem depth_of_product {x y : ℚ} (h : (x-28561)*(y-28561) = 20111^2) :
    Depth x = Depth y := by
  have hn : (x-28561)*(y-28561) ≠ 0 := by rw [h]; norm_num
  have hv := padicValRat.mul (p := 2) (mul_ne_zero_iff.mp hn).1 (mul_ne_zero_iff.mp hn).2
  rw [h, v_top_product] at hv
  have he : v₂ (x-28561) = -(v₂ (y-28561)) := by omega
  simp [Depth, he]

theorem dup_depth {x : ℚ} (h : Split x) :
    Dup x - 28561 ≠ 0 ∧ Depth x < Depth (Dup x) := by
  obtain ⟨hx, hsq, _, hsB⟩ := h
  have hx0 : x ≠ 0 := by linarith
  have ha : x-14400 ≠ 0 := by linarith
  have hb : x-28561 ≠ 0 := by linarith
  have hn : x^2-14400*28561 ≠ 0 := by
    have hh := (sq_lt_sq₀ (by norm_num : (0:ℚ) ≤ 28561) (by linarith : 0 ≤ x)).mpr hx
    linarith
  have hden : 4*x*(x-14400)*(x-28561) ≠ 0 := by positivity
  have vf : v₂ (Dup x) =
      2*v₂ (x^2-14400*28561) - (2+v₂ x+v₂ (x-14400)+v₂ (x-28561)) := by
    rw [Dup, padicValRat.div (pow_ne_zero _ hn) hden, padicValRat.pow,
      padicValRat.mul (by positivity) hb, padicValRat.mul (by positivity) ha,
      padicValRat.mul (by norm_num) hx0, v_four]
    norm_num
  have step : v₂ (Dup x) = -2 - (v₂ (x-28561)).natAbs := by
    by_cases hv : v₂ x < 0
    · have va := MagicSquareSecant35.v_sub_lt ha hx0 (by norm_num : (14400:ℚ) ≠ 0)
        (by rw [v_even]; omega)
      have vb := MagicSquareSecant35.v_sub_lt hb hx0 (by norm_num : (28561:ℚ) ≠ 0)
        (by rwa [v_top])
      have vn := MagicSquareSecant35.v_sub_lt hn (pow_ne_zero _ hx0)
        (by norm_num : (14400*28561:ℚ) ≠ 0) (by rw [padicValRat.pow, v_prod]; norm_num; omega)
      rw [va, vb, vn, padicValRat.pow] at vf
      rw [vf, vb, Int.natCast_natAbs, abs_of_neg hv]
      norm_num
      omega
    · have vx := MagicSquareSecant35.integral_square_unit 28561 (by decide +kernel)
        hsq hsB (le_of_not_gt hv)
      have va := MagicSquareSecant35.v_sub_lt ha hx0 (by norm_num : (14400:ℚ) ≠ 0)
        (by rw [vx, v_even]; decide)
      have vn := MagicSquareSecant35.v_sub_lt hn (pow_ne_zero _ hx0)
        (by norm_num : (14400*28561:ℚ) ≠ 0)
        (by rw [padicValRat.pow, vx, v_prod]; norm_num)
      have low := padicValRat.min_le_padicValRat_add (p := 2)
        (show x + -28561 ≠ 0 by simpa only [← sub_eq_add_neg] using hb)
      rw [padicValRat.neg, vx, v_top, min_self, ← sub_eq_add_neg] at low
      rw [va, vn, padicValRat.pow, vx] at vf
      rw [vf, Int.natCast_natAbs, abs_of_nonneg (show 0 ≤ v₂ (x-28561) by simpa using low)]
      norm_num
      omega
  have dv : v₂ (Dup x) < 0 := by omega
  have d0 : Dup x ≠ 0 := by intro h; rw [h, padicValRat.zero] at dv; omega
  have dB : Dup x - 28561 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, v_top] at dv
    omega
  have vd := MagicSquareSecant35.v_sub_lt dB d0 (by norm_num : (28561:ℚ) ≠ 0)
    (by rwa [v_top])
  refine ⟨dB, ?_⟩
  unfold Depth
  rw [vd]
  omega

#print axioms dup_sub_top
#print axioms depth_of_product
#print axioms dup_depth

end MagicSquares.Witness.OffsetRatio.Fixed120
