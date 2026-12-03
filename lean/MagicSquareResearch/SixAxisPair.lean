import Mathlib

/-! Algebraic checks for the arbitrary-degree obstruction to two pair relations. -/

namespace SixAxisPair

theorem row_recovery {K : Type*} [Field K] {r t i k x x' : K}
    (hi : k - i ≠ 0) (hx : x = r + i * t) (hx' : x' = r + k * t) :
    (x' - x) / (k - i) = t ∧ x - i * ((x' - x) / (k - i)) = r := by
  have ht : (x' - x) / (k - i) = t := by
    apply (div_eq_iff hi).mpr
    linear_combination hx' - hx
  exact ⟨ht, by rw [ht]; linear_combination hx⟩

theorem mixed_recovery {K : Type*} [Field K] {r t i j x y : K}
    (hx : x = r + i * t) (hy : y * t = r + j) (h : y + i ≠ 0) :
    (x + j) / (y + i) = t ∧ (x * y - i * j) / (y + i) = r := by
  constructor <;> apply (div_eq_iff h).mpr
  · linear_combination hx - hy
  · linear_combination y * hx + i * hy

/-- At a pole of x, the coefficient of x in the expression for another row. -/
theorem leading_cross_coefficient {K : Type*} [Field K] {i j k x y : K}
    (h : y + i ≠ 0) :
    x + (k - i) * ((x + j) / (y + i)) =
      (y + k) / (y + i) * x + (k - i) * j / (y + i) := by
  field_simp [h]
  ring

theorem leading_cross_coefficient_zero_iff {K : Type*} [Field K] {i k y : K}
    (h : y + i ≠ 0) : (y + k) / (y + i) = 0 ↔ y = -k := by
  rw [div_eq_zero_iff, or_iff_left h]
  exact ⟨eq_neg_of_add_eq_zero_left, fun he => by simp [he]⟩

/-- The four degree identities and the two pole-deficit bounds force small plane degree.
Swap the mixed pairs to obtain the bound with eA as well. -/
theorem two_mixed_degree_bound {d u v u' v' eA eB HR HC : ℕ}
    (hA : d + eA = u + v) (hB : d + eB = u' + v')
    (hR : d + HR = u + u') (hC : d + HC = v + v')
    (hRdef : u ≤ HR + 1) (hCdef : v ≤ HC + 1) : d ≤ 2 + eB := by
  omega

theorem mixed_degree_three_forces_sum_four {d u v u' v' eA eB : ℕ}
    (hA : d + eA = u + v) (hB : d + eB = u' + v')
    (hdA : d ≤ 2 + eA) (hdB : d ≤ 2 + eB)
    (heA : eA ≤ 1) (heB : eB ≤ 1) (hd : 3 ≤ d) :
    d = 3 ∧ eA = 1 ∧ eB = 1 ∧ u + v = 4 ∧ u' + v' = 4 := by
  omega

private theorem int_mem_three_of_square_le_three {x : ℤ} (h : x * x ≤ 3) :
    x = -1 ∨ x = 0 ∨ x = 1 := by
  have hl : -1 ≤ x := by
    by_contra! hl
    have hx : 0 ≤ -x - 2 := by omega
    nlinarith [mul_nonneg hx (show 0 ≤ -x + 2 by omega)]
  have hu : x ≤ 1 := by
    by_contra! hu
    have hx : 0 ≤ x - 2 := by omega
    nlinarith [mul_nonneg hx (show 0 ≤ x + 2 by omega)]
  omega

theorem gaussian_norm_not_three (z : GaussianInt) : z.norm ≠ 3 := by
  intro h
  obtain ⟨x, y⟩ := z
  have he : x * x + y * y = 3 := by simpa [Zsqrtd.norm_def] using h
  have hx := int_mem_three_of_square_le_three (show x * x ≤ 3 by nlinarith [mul_self_nonneg y])
  have hy := int_mem_three_of_square_le_three (show y * y ≤ 3 by nlinarith [mul_self_nonneg x])
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> norm_num at he

private theorem gaussian_norm_two_dvd {z : GaussianInt} (h : z.norm = 2) :
    (⟨1, 1⟩ : GaussianInt) ∣ z := by
  obtain ⟨x, y⟩ := z
  have he : x * x + y * y = 2 := by simpa [Zsqrtd.norm_def] using h
  have hx := int_mem_three_of_square_le_three (show x * x ≤ 3 by nlinarith [mul_self_nonneg y])
  have hy := int_mem_three_of_square_le_three (show y * y ≤ 3 by nlinarith [mul_self_nonneg x])
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> norm_num at he
  all_goals first
    | exact ⟨⟨1, 0⟩, by decide⟩
    | exact ⟨⟨0, 1⟩, by decide⟩
    | exact ⟨⟨-1, 0⟩, by decide⟩
    | exact ⟨⟨0, -1⟩, by decide⟩

theorem coprime_gaussian_norms_ne_four {a b : GaussianInt} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : IsCoprime a b) : a.norm + b.norm ≠ 4 := by
  intro h
  have ha₀ := GaussianInt.norm_pos.mpr ha
  have hb₀ := GaussianInt.norm_pos.mpr hb
  have ha₃ := gaussian_norm_not_three a
  have hb₃ := gaussian_norm_not_three b
  have ha₂ : a.norm = 2 := by omega
  have hb₂ : b.norm = 2 := by omega
  obtain ⟨s, t, hbez⟩ := hc
  obtain ⟨a', ha'⟩ := gaussian_norm_two_dvd ha₂
  obtain ⟨b', hb'⟩ := gaussian_norm_two_dvd hb₂
  have he : (⟨1, 1⟩ : GaussianInt) * (s * a' + t * b') = 1 := by
    rw [ha', hb'] at hbez
    linear_combination hbez
  have hn := congrArg Zsqrtd.norm he
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_one] at hn
  change 2 * (s * a' + t * b').norm = 1 at hn
  omega

/-- The arithmetic obstruction for two mixed pairs, with the geometric degree data as hypotheses. -/
theorem two_mixed_coprime_plane_degree_le_two {a b : GaussianInt}
    {d u v u' v' eA eB HR HC : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : IsCoprime a b)
    (hu : (u : ℤ) = a.norm) (hv : (v : ℤ) = b.norm)
    (hA : d + eA = u + v) (hB : d + eB = u' + v')
    (hR : d + HR = u + u') (hC : d + HC = v + v')
    (hRdef : u ≤ HR + 1) (hCdef : v ≤ HC + 1)
    (hRdef' : u' ≤ HR + 1) (hCdef' : v' ≤ HC + 1)
    (heA : eA ≤ 1) (heB : eB ≤ 1) : d ≤ 2 := by
  by_contra! hd
  have hdB := two_mixed_degree_bound hA hB hR hC hRdef hCdef
  have hdA := two_mixed_degree_bound hB hA (hR.trans (Nat.add_comm _ _))
    (hC.trans (Nat.add_comm _ _)) hRdef' hCdef'
  obtain ⟨_, _, _, hn, _⟩ :=
    mixed_degree_three_forces_sum_four hA hB hdA hdB heA heB (by omega)
  have hz : (u : ℤ) + (v : ℤ) = 4 := by exact_mod_cast hn
  rw [hu, hv] at hz
  exact coprime_gaussian_norms_ne_four ha hb hc hz

/-- Bézout makes the common kernel trivial, including when z is twice a point. -/
theorem coprime_common_kernel {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a b l m : R} {z : M}
    (h : l * a + m * b = 1) (ha : a • z = 0) (hb : b • z = 0) : z = 0 := by
  calc z = (l * a + m * b) • z := by rw [h, one_smul]
    _ = 0 := by rw [add_smul, mul_smul, mul_smul, ha, hb, smul_zero, smul_zero, add_zero]

/-- Equal kernels of the sum and difference multipliers leave just the CM directions. -/
theorem unit_associate_sum_difference {K : Type*} [Field K] [CharZero K]
    {a b J u : K} (ha : a ≠ 0) (hb : b ≠ 0) (hJ : J ^ 2 = -1)
    (hu : u = 1 ∨ u = -1 ∨ u = J ∨ u = -J) (h : a + b = u * (a - b)) :
    b = J * a ∨ b = -J * a := by
  rcases hu with hu | hu | hu | hu
  · rw [hu] at h
    exact (hb (by linear_combination h / 2)).elim
  · rw [hu] at h
    exact (ha (by linear_combination h / 2)).elim
  · rw [hu] at h
    have hs : 1 + J ≠ 0 := by
      intro he
      have hh : J = -1 := by linear_combination he
      norm_num [hh] at hJ
    apply Or.inl
    apply mul_left_cancel₀ hs
    linear_combination h - a * hJ
  · rw [hu] at h
    have hs : 1 - J ≠ 0 := by
      intro he
      have hh : J = 1 := by linear_combination -he
      norm_num [hh] at hJ
    apply Or.inr
    apply mul_left_cancel₀ hs
    linear_combination h - a * hJ

theorem cm_abscissae_excluded {x y : ℝ} (hx : 1 < x) (hy : 1 < y)
    (h : y = -x ∨ y = 1 / x) : False := by
  rcases h with h | h
  · linarith
  · have hr : 1 / x < 1 := (div_lt_iff₀ (show 0 < x by linarith)).mpr (by simpa using hx)
    linarith

/-- The formal scalar elimination used after conjugating two real images. -/
theorem real_images_scalar_elimination {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {a b a' b' : R} {z z' : M} (ha : a • z = a' • z') (hb : b • z = b' • z') :
    (a * b' - b * a') • z = 0 := by
  rw [sub_smul, mul_comm a b', mul_comm b a', mul_smul, mul_smul,
    ha, hb, ← mul_smul, ← mul_smul, mul_comm b' a', sub_self]

/-- A rational slope with integral Bézout coefficients factors through a common scalar. -/
theorem rational_slope_common_factor {R : Type*} [CommRing R]
    {a b m n l k : R} (h : n * a = m * b) (hbez : l * m + k * n = 1) :
    a = m * (l * a + k * b) ∧ b = n * (l * a + k * b) := by
  constructor
  · linear_combination -a * hbez + k * h
  · linear_combination -b * hbez - l * h

#print axioms row_recovery
#print axioms mixed_recovery
#print axioms leading_cross_coefficient
#print axioms leading_cross_coefficient_zero_iff
#print axioms two_mixed_degree_bound
#print axioms mixed_degree_three_forces_sum_four
#print axioms gaussian_norm_not_three
#print axioms coprime_gaussian_norms_ne_four
#print axioms two_mixed_coprime_plane_degree_le_two
#print axioms coprime_common_kernel
#print axioms unit_associate_sum_difference
#print axioms cm_abscissae_excluded
#print axioms real_images_scalar_elimination
#print axioms rational_slope_common_factor

end SixAxisPair
