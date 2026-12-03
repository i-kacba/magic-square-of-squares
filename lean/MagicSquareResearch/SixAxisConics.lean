import Mathlib

/-! Algebraic checks for the classification of elliptic relations over smooth base conics. -/

namespace SixAxisConics

def index (i : Fin 3) : ℤ := i.val - 1

def axisPair (p : Fin 3) : ℤ × ℤ := ![(-1, 0), (-1, 1), (0, 1)] p

inductive Candidate where
  | rows (p : Fin 3)
  | columns (p : Fin 3)
  | reciprocal (i j : Fin 3)
  | equal (i j : Fin 3)
  deriving DecidableEq, Fintype

/-- Coefficients in order r², rt, t², r, t, 1. -/
def coefficients : Candidate → Fin 6 → ℤ
  | .rows p =>
    let (i, k) := axisPair p
    ![1, i + k, i * k, -2, -(i + k), -1]
  | .columns p =>
    let (j, l) := axisPair p
    ![1, -2, -1, j + l, -(j + l), j * l]
  | .reciprocal i j =>
    let (a, b) := (index i, index j)
    ![1, a - 1, -a, b - 1, a * b - 1, -b]
  | .equal i j => ![0, -1, -index i, 1, 0, index j]

def equation {R : Type*} [CommRing R] (r t : R) : Candidate → R
  | .rows p =>
    let (i, k) := axisPair p
    (r + (i : R) * t - 1) * (r + (k : R) * t - 1) - 2
  | .columns p =>
    let (j, l) := axisPair p
    (r + (j : R) - t) * (r + (l : R) - t) - 2 * t ^ 2
  | .reciprocal i j => (r + (index i : R) * t - 1) * (r + (index j : R) - t) - 2 * t
  | .equal i j => r + (index j : R) - t * (r + (index i : R) * t)

theorem equation_from_coefficients {R : Type*} [CommRing R] (r t : R) (c : Candidate) :
    equation r t c = (coefficients c 0 : R) * r ^ 2 + (coefficients c 1 : R) * r * t +
      (coefficients c 2 : R) * t ^ 2 + (coefficients c 3 : R) * r +
      (coefficients c 4 : R) * t + (coefficients c 5 : R) := by
  cases c <;> simp [coefficients, equation] <;> ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem coefficients_injective : ∀ a b, coefficients a = coefficients b → a = b := by decide

private theorem leading_choice (c : Candidate) :
    coefficients c 0 = 1 ∨ (coefficients c 0 = 0 ∧ coefficients c 3 = 1) := by
  cases c <;> simp [coefficients]

/-- Each normalized candidate determines a different projective coefficient vector. -/
theorem proportional_coefficients_same_candidate {K : Type*} [Field K] [CharZero K]
    (a b : Candidate) (u : K) (hu : u ≠ 0)
    (h : ∀ k, (coefficients a k : K) = u * (coefficients b k : K)) : a = b := by
  have h0 := h 0
  have h3 := h 3
  have hu₁ : u = 1 := by
    rcases leading_choice a with ha | ⟨ha, ha'⟩ <;>
      rcases leading_choice b with hb | ⟨hb, hb'⟩
    · simpa [ha, hb, eq_comm] using h0
    · simp [ha, hb] at h0
    · exact (hu (by simpa [ha, hb, eq_comm] using h0)).elim
    · simpa [ha', hb', eq_comm] using h3
  apply coefficients_injective
  funext k
  exact_mod_cast (show (coefficients a k : K) = (coefficients b k : K) by simpa [hu₁] using h k)

def admissibleCandidate : Candidate → Bool
  | .rows _ | .columns _ => true
  | .reciprocal i j => decide ((1 + index i) * (1 + index j) < 2)
  | .equal i j => decide (i ≠ j)

set_option maxRecDepth 8192 in
theorem admissible_count :
    (Finset.univ.filter (fun c : Candidate => admissibleCandidate c = true)).card = 18 := by decide

/-- Three distinct missing entries in the six-point grid can only form either ordered
arithmetic progression. -/
theorem affine_missing_permutation {K : Type*} [Field K] [CharZero K]
    {a b c : ℤ} {B C E : K}
    (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)
    (hbc : b ≠ c) (hC : C ≠ 0)
    (hminus : -B + E = C * a) (h₀ : E = C * b) (hplus : B + E = C * c) :
    b = 0 ∧ E = 0 ∧ (B = C ∨ B = -C) := by
  have he : C * ((a : K) + (c : K) - 2 * (b : K)) = 0 := by
    linear_combination -hminus - hplus + 2 * h₀
  have hlin : a + c - 2 * b = 0 := by
    exact_mod_cast (mul_eq_zero.mp he).resolve_left hC
  have hb₀ : b = 0 := by omega
  have hE : E = 0 := by simpa [hb₀] using h₀
  refine ⟨hb₀, hE, ?_⟩
  have hh : c = 1 ∨ c = -1 := by omega
  rcases hh with hh | hh
  · exact Or.inl (by simpa [hE, hh] using hplus)
  · exact Or.inr (by simpa [hE, hh] using hplus)

theorem six_grid_constant_and_axis_coefficients {K : Type*} [Field K] [CharZero K]
    {A C D F : K} (h₀ : F + C = 0) (hminus : A - D + F = 0) (hplus : A + D + F = 0) :
    A = C ∧ D = 0 ∧ F = -C := by
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (hminus + hplus) / 2 - h₀
  · linear_combination (hplus - hminus) / 2
  · linear_combination h₀

theorem six_grid_forms_gt_one {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    1 < x ^ 2 + y ^ 2 + x * y ∧ 1 < x ^ 2 + y ^ 2 - x * y := by
  have hxy : 1 < x * y := by nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]
  constructor
  · nlinarith [sq_nonneg x, sq_nonneg y]
  · nlinarith [sq_nonneg (x - y)]

def quadraticValue {K : Type*} [CommRing K] (A B C D E F x y : K) : K :=
  A * x ^ 2 + B * x * y + C * y ^ 2 + D * x + E * y + F

theorem rectangle_mixed_coefficient_zero {K : Type*} [Field K]
    {A B C D E F x₁ x₂ y₁ y₂ : K} (hx : x₁ ≠ x₂) (hy : y₁ ≠ y₂)
    (h₁₁ : quadraticValue A B C D E F x₁ y₁ = 0)
    (h₁₂ : quadraticValue A B C D E F x₁ y₂ = 0)
    (h₂₁ : quadraticValue A B C D E F x₂ y₁ = 0)
    (h₂₂ : quadraticValue A B C D E F x₂ y₂ = 0) : B = 0 := by
  have h : B * (x₁ - x₂) * (y₁ - y₂) = 0 := by
    unfold quadraticValue at h₁₁ h₁₂ h₂₁ h₂₂
    linear_combination h₁₁ - h₁₂ - h₂₁ + h₂₂
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hy))).resolve_right
    (sub_ne_zero.mpr hx)

theorem tangent_product {K : Type*} [Field K] {A C p q h k : K}
    (hA : A ≠ 0) (hC : C ≠ 0) (hh : h ≠ 0) (hk : k ≠ 0)
    (hp : A * p = C * k) (hq : C * q = A * h) : (p / h) * (q / k) = 1 := by
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hh hk), one_mul]
  apply mul_left_cancel₀ (mul_ne_zero hA hC)
  linear_combination congrArg₂ (· * ·) hp hq

def retained (a : Fin 3) : ℚ × ℚ := ![(0, 1), (-1, 1), (-1, 0)] a

def tangentRatio (a : Fin 3) : ℚ := ![8, -1, 8] a

theorem tangent_ratio_formula (a : Fin 3) :
    let (x, y) := retained a
    (((index a : ℚ) - x) * ((index a : ℚ) - y)) / (((y - x) / 2) ^ 2) =
      tangentRatio a := by
  fin_cases a <;> norm_num [retained, index, tangentRatio]

theorem tangent_ratios_force_middle :
    ∀ a b, tangentRatio a * tangentRatio b = 1 → a = 1 ∧ b = 1 := by
  intro a b
  fin_cases a <;> fin_cases b <;> norm_num [tangentRatio]

theorem tangent_middle_reducible {K : Type*} [Field K] {A C : K} (h : A * (-1) = C)
    (x y : K) : A * (x ^ 2 - 1) + C * (y ^ 2 - 1) = A * (x - y) * (x + y) := by
  rw [← h]
  ring

private theorem int_mem_three_of_square_le_two {x : ℤ} (h : x * x ≤ 2) :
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

theorem gaussian_norm_two_dvd {z : GaussianInt} (h : z.norm = 2) :
    (⟨1, 1⟩ : GaussianInt) ∣ z := by
  obtain ⟨x, y⟩ := z
  have he : x * x + y * y = 2 := by simpa [Zsqrtd.norm_def] using h
  have hx := int_mem_three_of_square_le_two (show x * x ≤ 2 by nlinarith [mul_self_nonneg y])
  have hy := int_mem_three_of_square_le_two (show y * y ≤ 2 by nlinarith [mul_self_nonneg x])
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> norm_num at he
  all_goals first
    | exact ⟨⟨1, 0⟩, by decide⟩
    | exact ⟨⟨0, 1⟩, by decide⟩
    | exact ⟨⟨-1, 0⟩, by decide⟩
    | exact ⟨⟨0, -1⟩, by decide⟩

theorem gaussian_norm_two_not_coprime {a b : GaussianInt} (ha : a.norm = 2) (hb : b.norm = 2) :
    ¬ IsCoprime a b := by
  rintro ⟨s, t, h⟩
  obtain ⟨a', ha'⟩ := gaussian_norm_two_dvd ha
  obtain ⟨b', hb'⟩ := gaussian_norm_two_dvd hb
  have he : (⟨1, 1⟩ : GaussianInt) * (s * a' + t * b') = 1 := by
    rw [ha', hb'] at h
    linear_combination h
  have hn := congrArg Zsqrtd.norm he
  rw [Zsqrtd.norm_mul, Zsqrtd.norm_one] at hn
  change 2 * (s * a' + t * b').norm = 1 at hn
  omega

/-- Coprime coefficients in a degree-two/degree-two relation both have unit norm. -/
theorem equal_degree_two_forces_unit_norms {a b : GaussianInt} {n : ℤ} (hn : 0 < n)
    (ha : a.norm * n = 2) (hb : b.norm * n = 2) (hc : IsCoprime a b) :
    a.norm = 1 ∧ b.norm = 1 := by
  have he : a.norm = b.norm := mul_right_cancel₀ (ne_of_gt hn) (ha.trans hb.symm)
  have ha₀ := GaussianInt.norm_nonneg a
  have hp : a.norm ≠ 0 := by
    intro h
    simp [h] at ha
  have hbounded : a.norm ≤ 2 := by
    nlinarith [mul_nonneg ha₀ (show 0 ≤ n - 1 by omega)]
  have heither : a.norm = 1 ∨ a.norm = 2 := by omega
  rcases heither with hone | htwo
  · exact ⟨hone, he ▸ hone⟩
  · exact (gaussian_norm_two_not_coprime htwo (he ▸ htwo) hc).elim

/-- The nonzero imaginary part survives every real invertible fractional-linear map. -/
theorem real_mobius_preserves_nonreal {a b c d : ℝ} {z : ℂ}
    (hdet : a * d - b * c ≠ 0) (hz : z.im ≠ 0) :
    ((((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))) : ℂ).im ≠ 0 := by
  have hden : (c : ℂ) * z + (d : ℂ) ≠ 0 := by
    intro he
    have hc : c * z.im = 0 := by simpa [Complex.mul_im] using congrArg Complex.im he
    have hc₀ := (mul_eq_zero.mp hc).resolve_right hz
    have hd₀ : d = 0 := by simpa [hc₀] using congrArg Complex.re he
    exact hdet (by simp [hc₀, hd₀])
  have him :
      (((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))).im =
        (a * d - b * c) * z.im / Complex.normSq ((c : ℂ) * z + (d : ℂ)) := by
    rw [Complex.div_im, ← sub_div]
    congr 1
    simp [Complex.mul_im, Complex.mul_re]
    ring
  rw [him]
  exact div_ne_zero (mul_ne_zero hdet hz) (mt Complex.normSq_eq_zero.mp hden)

/-- The squared chord slope for the addition P + [i]P. -/
theorem norm_two_abscissa_formula {x y : ℂ} (hx : x ≠ 0) (hy : y ^ 2 = x ^ 3 - x) :
    ((Complex.I * y - y) / (-x - x)) ^ 2 = -(Complex.I / 2) * (x - x⁻¹) := by
  rw [div_pow]
  have hnum : (Complex.I * y - y) ^ 2 = (Complex.I - 1) ^ 2 * y ^ 2 := by ring
  have hden : -x - x = -2 * x := by ring
  have hi : (Complex.I - 1) ^ 2 = -2 * Complex.I := by linear_combination Complex.I_sq
  rw [hnum, hden, hi, hy]
  field_simp [hx]

theorem norm_two_abscissa_nonreal {x : ℝ} (hx : 1 < x) :
    (-(Complex.I / 2) * ((x : ℂ) - (x : ℂ)⁻¹)).im ≠ 0 := by
  have hx₀ : x ≠ 0 := by linarith
  have hd : x - x⁻¹ ≠ 0 := by
    intro he
    have hx₂ : x * x = 1 := calc
      x * x = x⁻¹ * x := congrArg (· * x) (sub_eq_zero.mp he)
      _ = 1 := inv_mul_cancel₀ hx₀
    nlinarith [mul_pos (sub_pos.mpr hx) (show 0 < x + 1 by linarith)]
  have hform : -(Complex.I / 2) * ((x : ℂ) - (x : ℂ)⁻¹) =
      ((-(x - x⁻¹) / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hform]
  simpa [Complex.mul_im] using
    (sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp hd)) : x⁻¹ - x ≠ 0)

theorem torsion_abscissa_ranges {x : ℝ} (hx : 1 < x) :
    1 < (x + 1) / (x - 1) ∧ |(-1) / x| < 1 ∧ |(1 - x) / (x + 1)| < 1 := by
  have h0 : 0 < x := by linarith
  have h1 : 0 < x + 1 := by linarith
  refine ⟨(lt_div_iff₀ (sub_pos.mpr hx)).mpr (by linarith), abs_lt.mpr ⟨?_, ?_⟩,
    abs_lt.mpr ⟨?_, ?_⟩⟩
  · exact (lt_div_iff₀ h0).mpr (by linarith)
  · exact (div_lt_iff₀ h0).mpr (by linarith)
  · exact (lt_div_iff₀ h1).mpr (by linarith)
  · exact (div_lt_iff₀ h1).mpr (by linarith)

#print axioms equation_from_coefficients
#print axioms proportional_coefficients_same_candidate
#print axioms admissible_count
#print axioms affine_missing_permutation
#print axioms six_grid_constant_and_axis_coefficients
#print axioms six_grid_forms_gt_one
#print axioms rectangle_mixed_coefficient_zero
#print axioms tangent_product
#print axioms tangent_ratio_formula
#print axioms tangent_ratios_force_middle
#print axioms tangent_middle_reducible
#print axioms gaussian_norm_two_not_coprime

#print axioms equal_degree_two_forces_unit_norms
#print axioms real_mobius_preserves_nonreal
#print axioms norm_two_abscissa_formula
#print axioms norm_two_abscissa_nonreal
#print axioms torsion_abscissa_ranges

end SixAxisConics
