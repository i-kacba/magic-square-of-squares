import MagicSquareResearch.WitnessRotation

/-! Certification of every signed error in the `(0,1,3)` relative-phase
experiment with the unit parameter `2 ≤ n ≤ 256`. -/

namespace MagicSquares.Witness.Rotation

open MagicSquareCenter.Rotation

def pythagoreanSeed (n : ℕ) : Point :=
  let x : ℚ := n
  ((x^2 - 1) / (x^2 + 1), 2*x / (x^2 + 1))

def gapPhase (n : ℕ) : Point := gaussianMul (pythagoreanSeed n) (pythagoreanSeed n)

def gapCube (n : ℕ) : Point := gaussianMul (gaussianMul (gapPhase n) (gapPhase n)) (gapPhase n)

private def sign (s : Bool) : ℚ := if s then 1 else -1

def gapError (n : ℕ) (s t : Bool) : Point :=
  let p := gapPhase n
  let q := gapCube n
  (1 + sign s * p.1 + sign t * q.1, sign s * p.2 + sign t * q.2)

theorem gap_phase_square (n : ℕ) : SquarePhase (gapPhase n) := by
  refine ⟨pythagoreanSeed n, ?_, rfl⟩
  dsimp [pythagoreanSeed, normSq]
  have hn : (n : ℚ)^2 + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem gap_cube_square (n : ℕ) : SquarePhase (gapCube n) :=
  square_phase_mul (square_phase_mul (gap_phase_square n) (gap_phase_square n)) (gap_phase_square n)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private theorem gap_norm_scan :
    ∀ (i : Fin 255) (s t : Bool), ¬ IsSquare (normSq (gapError (i.val + 2) s t)) := by
  decide +kernel

/-- Every error across the exact finite experiment has irrational length.
The four sign assignments suffice up to a global negation. -/
theorem gap_error_norm_not_square {n : ℕ} (hlo : 2 ≤ n) (hhi : n ≤ 256) (s t : Bool) :
    ¬ IsSquare (normSq (gapError n s t)) := by
  have hi : n - 2 < 255 := by omega
  simpa only [Nat.sub_add_cancel hlo] using gap_norm_scan ⟨n - 2, hi⟩ s t

theorem no_rational_unit_rotation_for_gap {n : ℕ}
    (hlo : 2 ≤ n) (hhi : n ≤ 256) (s t : Bool) :
    ¬ ∃ v : Point, normSq v = 1 ∧
      v.2 + sign s * (gaussianMul v (gapPhase n)).2 +
        sign t * (gaussianMul v (gapCube n)).2 = 0 := by
  rintro ⟨v, hv, hrel⟩
  let D := gapError n s t
  have him : (gaussianMul v D).2 = 0 := by
    change (gaussianMul v (gapError n s t)).2 = 0
    simp only [gaussianMul, gapError] at hrel ⊢
    linear_combination hrel
  have hnorm := normSq_gaussianMul v D
  rw [hv, one_mul] at hnorm
  change (gaussianMul v D).1^2 + (gaussianMul v D).2^2 = normSq D at hnorm
  rw [him] at hnorm
  exact gap_error_norm_not_square hlo hhi s t
    ⟨(gaussianMul v D).1, by simpa [pow_two] using hnorm.symm⟩

#print axioms gap_phase_square
#print axioms gap_cube_square
#print axioms gap_error_norm_not_square
#print axioms no_rational_unit_rotation_for_gap

end MagicSquares.Witness.Rotation
