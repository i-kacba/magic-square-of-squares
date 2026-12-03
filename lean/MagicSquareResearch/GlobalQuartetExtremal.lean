import MagicSquareResearch.GlobalQuartetControls

/-! Two genuine four-block configurations distinguish the two nonzero
determinant magnitudes of a four-by-four sign matrix. -/

namespace GlobalQuartet.Controls

private def factors : Fin 4 → GaussianInt := ![⟨2,1⟩,⟨3,2⟩,⟨5,2⟩,⟨6,1⟩]

private def H : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,1,1,1; 1,-1,1,-1; 1,1,-1,-1; 1,-1,-1,1]

private def T : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1,1,1,1; 1,-1,1,1; 1,1,-1,1; 1,1,1,-1]

private def make (M : Matrix (Fin 4) (Fin 4) ℤ) (j : Fin 4) : GaussianInt :=
  ∏ i : Fin 4, if M j i=1 then factors i else star (factors i)

private def d (M : Matrix (Fin 4) (Fin 4) ℤ) (j : Fin 4) := ((make M j)^4).im

private theorem abs_det_H : |H.det|=16 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four,Matrix.det_fin_three]
  decide +kernel

private theorem abs_det_T : |T.det|=8 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four,Matrix.det_fin_three]
  decide +kernel

/-- At four distinct split primes, the same center supports primitive,
distinct square pairs for both determinants. The prescribed layout fails
at both equations in each fixture. -/
theorem four_block_determinants :
    (69745:ℕ).primeFactors=({5,13,29,37}:Finset ℕ) ∧
    (∀ i, (factors i).norm.natAbs=![5,13,29,37] i) ∧
    (∀ j, make H j=fourBlocks j) ∧ |H.det|=16 ∧ |T.det|=8 ∧
    ExactPairs 69745 (make H) ∧ ExactPairs 69745 (make T) ∧
    (d H 0 + d H 1 ≠ d H 2 ∧ d H 0 - d H 1 ≠ d H 3) ∧
    (d T 0 + d T 1 ≠ d T 2 ∧ d T 0 - d T 1 ≠ d T 3) := by
  have E : ∀ j, make H j=fourBlocks j := by decide +kernel
  refine ⟨?_,by decide +kernel,E,abs_det_H,abs_det_T,?_,?_,by decide +kernel,by decide +kernel⟩
  · decide +kernel
  · rw [funext E]
    exact four_block_hadamard.1
  · unfold ExactPairs
    decide +kernel

/-- The larger edge in any ordering would be a sum of two absolute
corner offsets. Neither fixture has any such triple. -/
theorem four_block_no_reordering :
    (∀ i j k, |d H i| + |d H j| ≠ |d H k|) ∧
    (∀ i j k, |d T i| + |d T j| ≠ |d T k|) := by
  decide +kernel

#print axioms four_block_determinants
#print axioms four_block_no_reordering

end GlobalQuartet.Controls
