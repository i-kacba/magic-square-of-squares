import MagicSquareResearch.AllScalesPhaseNormalize
import MagicSquareResearch.SparsePhasePrimeSquare

/-! Sparse Gaussian phase relations force a repeated center prime on every
scale of a positive, distinct magic square. -/
namespace MagicSquareCenter.GaussianWords

open ThreePrimeResidual GlobalQuartet

/-- A nonzero phase relation in μ₄ omitting one pair forces a prime square
in the center root and in the offset of one of the other three pairs. -/
theorem sparse_phase_common_square_all_scales {e : ℕ} {a b : ℤ} (he : 0 < e)
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs = e^2)
    (fit : ∀ j, |offset (w j)| = |directions a b j|)
    (n : Fin 4 → ℤ) (nz : n ≠ 0) (o : Fin 4) (zero : n o = 0)
    (torsion : (∏ j, gaussPhase (w j)^n j)^4 = 1) :
    ∃ (p : ℕ) (j : Fin 4), j ≠ o ∧ p.Prime ∧ p % 4 = 1 ∧
      p^2 ∣ e ∧ (p : ℤ)^2 ∣ directions a b j ∧ (2 ≤ j → p % 8 = 1) := by
  obtain ⟨d, k, u, v, z, root, pos, prim, inj, square, norm, fits, offsets, phase⟩ :=
    AllScalesPhase.primitive_words he distinct sq w wn fit
  have reduced : (∏ j, gaussPhase (z j)^n j)^4 = 1 := by
    simpa only [phase] using torsion
  obtain ⟨p, j, different, prime, split, repeated, divides, edge⟩ :=
    sparse_phase_common_square pos prim inj square z norm fits n nz o zero reduced
  have rootDvd : d ∣ e := root ▸ dvd_mul_left d k
  have offsetDvd : directions u v j ∣ directions a b j := by
    rw [offsets j]
    exact dvd_mul_left _ _
  exact ⟨p, j, different, prime, split, repeated.trans rootDvd, divides.trans offsetDvd, edge⟩

/-- Every nonzero μ₄ relation of matching words has full support when the
center root is squarefree. -/
theorem full_support_of_squarefree_phase_relation {e : ℕ} {a b : ℤ} (he : 0 < e)
    (sf : Squarefree e) (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs = e^2)
    (fit : ∀ j, |offset (w j)| = |directions a b j|)
    (n : Fin 4 → ℤ) (nz : n ≠ 0) (torsion : (∏ j, gaussPhase (w j)^n j)^4 = 1) :
    ∀ o, n o ≠ 0 := by
  intro o zero
  obtain ⟨p, _, _, hp, _, repeated, _, _⟩ :=
    sparse_phase_common_square_all_scales he distinct sq w wn fit n nz o zero torsion
  exact hp.ne_one (Nat.isUnit_iff.mp (sf p (by simpa only [pow_two] using repeated)))

/-- The full-support conclusion for a grid given by its eight magic lines. -/
theorem full_support_of_squarefree_phase_relation_of_lines {g : Fin 3 → Fin 3 → ℤ}
    {s : ℤ} {e : ℕ} (lines : Lines g s) (center : g 1 1 = (e : ℤ)^2)
    (sf : Squarefree e) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs = e^2)
    (fit : ∀ j, |offset (w j)| = |directions (g 0 0 - g 1 1) (g 0 2 - g 1 1) j|)
    (n : Fin 4 → ℤ) (nz : n ≠ 0) (torsion : (∏ j, gaussPhase (w j)^n j)^4 = 1) :
    ∀ o, n o ≠ 0 := by
  obtain ⟨pos, normal⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  exact full_support_of_squarefree_phase_relation pos sf
    (by rw [← normal]; exact distinct) (by rw [← normal]; exact sq)
    w wn fit n nz torsion

#print axioms sparse_phase_common_square_all_scales
#print axioms full_support_of_squarefree_phase_relation
#print axioms full_support_of_squarefree_phase_relation_of_lines

end MagicSquareCenter.GaussianWords
