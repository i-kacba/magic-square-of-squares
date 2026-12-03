import MagicSquareResearch.Offsets
import Mathlib.Tactic.NormNum.NatSqrt

/-! Exact controls for the arithmetic examples in Literature.md. -/

namespace MagicSquareLiterature

open MagicSquareCenter

set_option maxRecDepth 4096 in
private theorem lowerRoot65 :
    ∀ x : Fin 65,
      (Nat.sqrt (8450 - (x : ℕ)^2))^2 = 8450 - (x : ℕ)^2 →
        (x : ℕ) = 13 ∨ (x : ℕ) = 23 ∨ (x : ℕ) = 35 ∨ (x : ℕ) = 47 := by
  intro x
  fin_cases x <;> norm_num

/-- All positive square-pair offsets at center 65², including scaled pairs. -/
theorem offsets65_complete (d : ℤ) :
    Offset 65 d ↔ d = 2016 ∨ d = 3000 ∨ d = 3696 ∨ d = 4056 := by
  constructor
  · rintro ⟨hd, ⟨_, x, hx⟩, ⟨_, y, hy⟩⟩
    norm_num at hx hy
    have hx_lt_int : (x : ℤ) < 65 := by
      by_contra! h
      have hs : (65 : ℤ)^2 ≤ (x : ℤ)^2 := pow_le_pow_left₀ (by norm_num) h 2
      rw [← hx] at hs
      norm_num at hs
      omega
    have hx_lt : x < 65 := by exact_mod_cast hx_lt_int
    have hsum_int : (x : ℤ)^2 + (y : ℤ)^2 = 8450 := by
      rw [← hx, ← hy]
      ring
    have hsum : x^2 + y^2 = 8450 := by exact_mod_cast hsum_int
    have hy_sq : 8450 - x^2 = y^2 := by omega
    have hl := lowerRoot65 ⟨x, hx_lt⟩ (by
      change (Nat.sqrt (8450 - x^2))^2 = 8450 - x^2
      rw [hy_sq]
      simp)
    change x = 13 ∨ x = 23 ∨ x = 35 ∨ x = 47 at hl
    rcases hl with rfl | rfl | rfl | rfl <;> norm_num at hx ⊢ <;> omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨by norm_num, ⟨by norm_num, 47, by norm_num⟩, ⟨by norm_num, 79, by norm_num⟩⟩
    · exact ⟨by norm_num, ⟨by norm_num, 35, by norm_num⟩, ⟨by norm_num, 85, by norm_num⟩⟩
    · exact ⟨by norm_num, ⟨by norm_num, 23, by norm_num⟩, ⟨by norm_num, 89, by norm_num⟩⟩
    · exact ⟨by norm_num, ⟨by norm_num, 13, by norm_num⟩, ⟨by norm_num, 91, by norm_num⟩⟩

private def hourglassCenter : ℤ := 1081235918365^2

private def hourglassTop : ℤ := 72545772215^2 + 1392029422601^2 + 1527110141803^2

/-- The example on p. 4 of Pierrat–Thiriet–Zimmermann has exact opposite pairs
and a nonzero row error that is divisible by 2^57 but not 2^58. -/
theorem published_hourglass_error :
    (72545772215 : ℤ)^2 + 1527376618015^2 = 2 * hourglassCenter ∧
    (1392029422601 : ℤ)^2 + 632768764193^2 = 2 * hourglassCenter ∧
    (1527110141803 : ℤ)^2 + 77954070629^2 = 2 * hourglassCenter ∧
    hourglassTop - 3 * hourglassCenter = 5328105 * 2^57 ∧
    (2 : ℤ)^57 ∣ hourglassTop - 3 * hourglassCenter ∧
    ¬ (2 : ℤ)^58 ∣ hourglassTop - 3 * hourglassCenter ∧
    hourglassTop ≠ 3 * hourglassCenter := by
  norm_num [hourglassCenter, hourglassTop, Int.dvd_iff_emod_eq_zero]

/-- Every positive modulus admits a positive, distinct magic grid whose entries
are all congruent to 1 modulo that modulus. -/
theorem single_modulus_control (M : ℤ) (hM : 0 < M) :
    ∃ (g : Fin 3 → Fin 3 → ℤ) (s : ℤ), Lines g s ∧ g.Injective2 ∧
      ∀ i j, 0 < g i j ∧ M ∣ g i j - 1 := by
  let e : ℤ := 4 * M + 1
  let g := grid (e^2) M (3*M)
  have he : 4*M < e^2 := by
    dsimp [e]
    nlinarith [sq_nonneg M]
  have hg (i j : Fin 3) : g i j = e^2 + M * grid 0 1 3 i j := by
    fin_cases i <;> fin_cases j <;> simp [g, grid] <;> ring
  have hinj : ∀ i k j l : Fin 3,
      grid 0 1 3 i j = grid 0 1 3 k l → i = k ∧ j = l := by decide
  refine ⟨g, 3 * e^2, grid_lines _ _ _, ?_, ?_⟩
  · intro i k j l h
    apply hinj i k j l
    rw [hg, hg] at h
    exact mul_left_cancel₀ (ne_of_gt hM) (add_left_cancel h)
  · intro i j
    rw [hg]
    constructor
    · fin_cases i <;> fin_cases j <;> simp [grid] <;> linarith
    · refine ⟨16 * M + 8 + grid 0 1 3 i j, ?_⟩
      dsimp [e]
      ring

#print axioms offsets65_complete
#print axioms published_hourglass_error
#print axioms single_modulus_control

end MagicSquareLiterature
