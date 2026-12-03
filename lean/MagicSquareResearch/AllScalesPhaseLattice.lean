import MagicSquareResearch.AllScalesPhaseNormalize
import MagicSquareResearch.SquarefreePhaseLattice

/-! Exact integer phase relations on a squarefree center, on any grid scale. -/
namespace MagicSquareCenter.PhaseRelations

open ThreePrimeResidual GlobalQuartet SquarefreeResidualProfiles

/-- At a squarefree center root the μ₄ relations of the supplied matching
words are trivial or generated over the integers by one signed permutation of 1122. -/
theorem squarefree_word_phase_lattice_all_scales {e : ℕ} {a b : ℤ}
    (he : 0 < e) (sf : Squarefree e)
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs = e^2)
    (fit : ∀ j, |offset (w j)| = |directions a b j|) :
    (∀ n : Fin 4 → ℤ, (∏ j, gaussPhase (w j)^n j)^4 = 1 ↔ n = 0) ∨
    ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool), ∀ n : Fin 4 → ℤ,
      (∏ j, gaussPhase (w j)^n j)^4 = 1 ↔ ∃ z : ℤ, ∀ j, n j = z*signed (1,1,2,2) σ s j := by
  obtain ⟨d, k, u, v, z, root, pos, prim, inj, square, norm, fits, _, phase⟩ :=
    AllScalesPhase.primitive_words he distinct sq w wn fit
  have dsf : Squarefree d := Squarefree.squarefree_of_dvd (root ▸ dvd_mul_left d k) sf
  simpa only [phase] using squarefree_word_phase_lattice pos dsf prim inj square z norm fits

/-- The same lattice classification for a grid given by its eight magic lines. -/
theorem squarefree_word_phase_lattice_of_lines {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1 = (e : ℤ)^2) (sf : Squarefree e)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs = e^2)
    (fit : ∀ j, |offset (w j)| = |directions (g 0 0 - g 1 1) (g 0 2 - g 1 1) j|) :
    (∀ n : Fin 4 → ℤ, (∏ j, gaussPhase (w j)^n j)^4 = 1 ↔ n = 0) ∨
    ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool), ∀ n : Fin 4 → ℤ,
      (∏ j, gaussPhase (w j)^n j)^4 = 1 ↔ ∃ z : ℤ, ∀ j, n j = z*signed (1,1,2,2) σ s j := by
  obtain ⟨pos, normal⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  exact squarefree_word_phase_lattice_all_scales pos sf
    (by rw [← normal]; exact distinct) (by rw [← normal]; exact sq) w wn fit

#print axioms squarefree_word_phase_lattice_all_scales
#print axioms squarefree_word_phase_lattice_of_lines

end MagicSquareCenter.PhaseRelations
