import MagicSquareResearch.EFERungeBDExplicit

namespace ThreePrimeResidual.EFERungeBD

open FullPrime EFEFullPrime EFEPhaseTorus

/-- The two reciprocal fixed points distinguish the Runge value for every
sign choice. In particular its Laurent class modulo the determinant is nonconstant. -/
theorem nonconstant_on_curve {K : Type*} [Field K] [CharZero K] (d s t v : Bool) :
    ∃ x₁ x₂ y : K, x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ y ≠ 0 ∧
      equation (if d then .D else .B) x₁ y s t v = 0 ∧
      equation (if d then .D else .B) x₂ y s t v = 0 ∧
      eval x₁ y (functionTerms d (signed s 1) (signed t 1) (signed v 1)) ≠
      eval x₂ y (functionTerms d (signed s 1) (signed t 1) (signed v 1)) := by
  refine ⟨1,-1,1,one_ne_zero,neg_ne_zero.mpr one_ne_zero,one_ne_zero,?_,?_,?_⟩
  · rw [EFEPhaseBoundary.branch_model]
    cases d <;> cases s <;> cases t <;> cases v <;> norm_num [EFEBDBranch.clearedDet,signed]
  · rw [EFEPhaseBoundary.branch_model]
    cases d <;> cases s <;> cases t <;> cases v <;> norm_num [EFEBDBranch.clearedDet,signed]
  · cases d <;> cases s <;> cases t <;> cases v <;>
      norm_num [functionTerms,half,reflect,eval,termEval,signed,zpow_neg]

#print axioms nonconstant_on_curve

end ThreePrimeResidual.EFERungeBD
