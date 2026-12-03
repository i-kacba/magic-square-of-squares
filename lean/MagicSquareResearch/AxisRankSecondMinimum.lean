import Mathlib

/-! The integer gap used in `cor:second-minimum` of `Manuscript.tex`. -/
namespace AxisRankSecondMinimum

/-- Two distinct odd numerators over the same denominator, with odd square
numerator-plus-denominator, force a cubic gap for the larger numerator. -/
theorem cubic_gap {b q₁ q₂ r₁ r₂ : ℤ}
    (hb : 0 ≤ b) (hq₁ : 0 < q₁) (hq : q₁ < q₂) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hbase : b < q₁ ^ 2) (he₁ : r₁ ^ 2 = q₁ ^ 2 + b) (he₂ : r₂ ^ 2 = q₂ ^ 2 + b)
    (hoq₁ : Odd q₁) (hoq₂ : Odd q₂) (hor₁ : Odd r₁) (hor₂ : Odd r₂) :
    32 * b ^ 2 ≤ (q₂ ^ 2 - b) ^ 3 := by
  have hq₂ := hq₁.trans hq
  have hqSq : q₁ ^ 2 < q₂ ^ 2 := (sq_lt_sq₀ hq₁.le hq₂.le).mpr hq
  have hr : r₁ < r₂ := (sq_lt_sq₀ hr₁.le hr₂.le).mp (by linarith only [he₁, he₂, hqSq])
  let u := q₂ - q₁
  let v := r₂ - r₁
  let d := q₂ ^ 2 - b
  have hu : 0 < u := sub_pos.mpr hq
  have hv : 0 < v := sub_pos.mpr hr
  have hd : 0 < d := sub_pos.mpr (hbase.trans hqSq)
  have hsumQ : 0 < q₁ + q₂ := add_pos hq₁ hq₂
  have hrect : u * (q₁ + q₂) = v * (r₁ + r₂) := by
    dsimp [u, v]
    nlinarith only [he₁, he₂]

  -- The slope u/v is bounded between r₂/q₂ and r₁/q₁.
  have hmono : r₂ * q₁ ≤ r₁ * q₂ := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hdiff : (r₁ * q₂) ^ 2 - (r₂ * q₁) ^ 2 = b * (q₂ ^ 2 - q₁ ^ 2) := by
      calc
        _ = r₁ ^ 2 * q₂ ^ 2 - r₂ ^ 2 * q₁ ^ 2 := by ring
        _ = _ := by rw [he₁, he₂]; ring
    linarith only [hdiff, mul_nonneg hb (sub_nonneg.mpr hqSq.le)]
  have hlower : v * r₂ ≤ u * q₂ := by
    apply (mul_le_mul_iff_right₀ hsumQ).mp
    nlinarith only [mul_le_mul_of_nonneg_left hmono hv.le,
      congrArg (fun z : ℤ => z * q₂) hrect]
  have hsumR : (r₁ + r₂) ^ 2 < 2 * (q₁ + q₂) ^ 2 := by
    have hupper : (r₁ + r₂) * q₁ ≤ (q₁ + q₂) * r₁ := by nlinarith only [hmono]
    have hupperSq := (sq_le_sq₀ (by positivity : 0 ≤ (r₁ + r₂) * q₁)
      (by positivity : 0 ≤ (q₁ + q₂) * r₁)).mpr hupper
    have hr₁Sq : r₁ ^ 2 < 2 * q₁ ^ 2 := by linarith only [he₁, hbase]
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < q₁ ^ 2)).mp
    nlinarith only [hupperSq, mul_lt_mul_of_pos_left hr₁Sq (by positivity : 0 < (q₁ + q₂) ^ 2)]

  have hgPos : 0 < 2 * v ^ 2 - u ^ 2 := by
    have hrectSq := congrArg (fun z : ℤ => z ^ 2) hrect
    have hlt : u ^ 2 * (q₁ + q₂) ^ 2 < (2 * v ^ 2) * (q₁ + q₂) ^ 2 := by
      nlinarith only [hrectSq, mul_lt_mul_of_pos_left hsumR (by positivity : 0 < v ^ 2)]
    exact sub_pos.mpr ((mul_lt_mul_iff_left₀ (by positivity : 0 < (q₁ + q₂) ^ 2)).mp hlt)
  have hgFour : 4 ≤ 2 * v ^ 2 - u ^ 2 := by
    obtain ⟨j₁, hj₁⟩ := hoq₁
    obtain ⟨j₂, hj₂⟩ := hoq₂
    obtain ⟨k₁, hk₁⟩ := hor₁
    obtain ⟨k₂, hk₂⟩ := hor₂
    have hmultiple : 2 * v ^ 2 - u ^ 2 = 4 * (2 * (k₂ - k₁) ^ 2 - (j₂ - j₁) ^ 2) := by
      dsimp [u, v]
      rw [hj₁, hj₂, hk₁, hk₂]
      ring
    omega

  have hlowerSq := (sq_le_sq₀ (by positivity : 0 ≤ v * r₂)
    (by positivity : 0 ≤ u * q₂)).mpr hlower
  have hvBound : v ^ 2 * (q₂ ^ 2 + b) ≤ u ^ 2 * q₂ ^ 2 := by
    rw [← he₂]
    nlinarith only [hlowerSq]
  have hgBound : 4 * q₂ ^ 2 ≤ v ^ 2 * d := by
    dsimp [d]
    nlinarith only [hvBound, mul_le_mul_of_nonneg_right hgFour (sq_nonneg q₂)]
  have huBound : 4 * (q₂ ^ 2 + b) ≤ u ^ 2 * d := by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < q₂ ^ 2)).mp
    nlinarith only [mul_le_mul_of_nonneg_right hgBound (by positivity : 0 ≤ q₂ ^ 2 + b),
      mul_le_mul_of_nonneg_right hvBound hd.le]
  have hsumSq : 4 * b ≤ (q₁ + q₂) ^ 2 := by
    have h := (sq_le_sq₀ (by positivity : 0 ≤ 2 * q₁) hsumQ.le).mpr (by linarith only [hq])
    nlinarith only [hbase, h]
  have hprod : u * (q₁ + q₂) ≤ d := by
    dsimp [u, d]
    nlinarith only [hbase]
  have hprodSq := (sq_le_sq₀ (by positivity : 0 ≤ u * (q₁ + q₂)) hd.le).mpr hprod
  calc
    32 * b ^ 2 = (8 * b) * (4 * b) := by ring
    _ ≤ (8 * b) * (q₁ + q₂) ^ 2 := mul_le_mul_of_nonneg_left hsumSq (by positivity)
    _ ≤ (u ^ 2 * d) * (q₁ + q₂) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      dsimp [d] at huBound ⊢
      linarith only [hbase, hqSq, huBound]
    _ = (u * (q₁ + q₂)) ^ 2 * d := by ring
    _ ≤ d ^ 3 := by
      simpa only [pow_succ] using mul_le_mul_of_nonneg_right hprodSq hd.le

#print axioms cubic_gap

end AxisRankSecondMinimum
