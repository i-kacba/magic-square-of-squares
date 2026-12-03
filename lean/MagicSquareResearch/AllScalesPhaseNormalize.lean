import MagicSquareResearch.AllScalesPhaseWords
import MagicSquareResearch.Offsets
import MagicSquareResearch.Primitive

/-! Primitive normalization that preserves the phases of any four supplied
Gaussian representatives of the opposite pairs. -/
namespace AllScalesPhase

open MagicSquareCenter ThreePrimeResidual GlobalQuartet

/-- Write a positive magic grid in centered form at its specified root. -/
theorem centered_of_lines {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1 = (e : ℤ)^2) (positive : 0 < g 1 1) :
    0 < e ∧ g = grid ((e : ℤ)^2) (g 0 0 - g 1 1) (g 0 2 - g 1 1) := by
  constructor
  · refine Nat.pos_of_ne_zero ?_
    intro zero
    simp [center, zero] at positive
  · exact ((lines_iff g s).mp lines).2.trans
      (congrArg (fun m => grid m (g 0 0 - g 1 1) (g 0 2 - g 1 1)) center)

/-- Remove the common scale of the grid and carry every supplied phase to
a matching word on the primitive grid. -/
theorem primitive_words {e : ℕ} {a b : ℤ} (he : 0 < e)
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs = e^2)
    (fit : ∀ j, |offset (w j)| = |directions a b j|) :
    ∃ (d k : ℕ) (u v : ℤ) (z : Fin 4 → G),
      e = k*d ∧ 0 < d ∧ Primitive (grid ((d : ℤ)^2) u v) ∧
      (grid ((d : ℤ)^2) u v).Injective2 ∧
      (∀ i j, PositiveSquare (grid ((d : ℤ)^2) u v i j)) ∧
      (∀ j, (z j).norm.natAbs = d^2) ∧
      (∀ j, |offset (z j)| = |directions u v j|) ∧
      (∀ j, directions a b j = (k : ℤ)^2 * directions u v j) ∧
      (∀ j, gaussPhase (w j) = gaussPhase (z j)) := by
  induction e using Nat.strong_induction_on generalizing a b w with
  | h e ih =>
    by_cases prim : Primitive (grid ((e : ℤ)^2) a b)
    · exact ⟨e, 1, a, b, w, by simp, he, prim, distinct, sq, wn, fit, by simp, fun _ => rfl⟩
    · unfold Primitive at prim
      push Not at prim
      obtain ⟨p, hp, all⟩ := prim
      obtain ⟨e', a', b', root, pos, smaller, distinct', sq', scale⟩ :=
        centered_divide_prime hp he distinct sq all
      have center : (e : ℤ)^2 = (p : ℤ)^2 * (e' : ℤ)^2 := by
        simpa [grid] using scale 1 1
      have cornerA : a = (p : ℤ)^2 * a' := by
        have H : (e : ℤ)^2 + a = (p : ℤ)^2 * ((e' : ℤ)^2 + a') := by
          simpa [grid] using scale 0 0
        rw [center] at H
        linear_combination H
      have cornerB : b = (p : ℤ)^2 * b' := by
        have H : (e : ℤ)^2 + b = (p : ℤ)^2 * ((e' : ℤ)^2 + b') := by
          simpa [grid] using scale 0 2
        rw [center] at H
        linear_combination H
      have offsets (j : Fin 4) : directions a b j = (p : ℤ)^2 * directions a' b' j := by
        fin_cases j <;> simp [directions, cornerA, cornerB] <;> ring
      choose reduced _ reducedNorm reducedFit reducedPhase using
        fun j => AllScalesPhase.divide_word hp root (wn j) (fit j) (offsets j)
      obtain ⟨d, k, u, v, z, split, dpos, primitive, inj, square, norm, fits, scales, phases⟩ :=
        ih e' smaller pos distinct' sq' reduced reducedNorm reducedFit
      refine ⟨d, p*k, u, v, z, ?_, dpos, primitive, inj, square, norm, fits, ?_, ?_⟩
      · rw [root, split, mul_assoc]
      · intro j
        rw [offsets j, scales j, Nat.cast_mul, mul_pow, mul_assoc]
      · intro j
        exact (reducedPhase j).trans (phases j)

#print axioms centered_of_lines
#print axioms primitive_words

end AllScalesPhase
