import MagicSquareResearch.EdgeJ01GammaCertificate

/-! The supplied quartic coefficients are checked against the source
formulas, which completes the arithmetic derivation of the numerator. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan.GammaFormula

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem source_covariant (i : Fin 3) (j : Fin 5) :
    (covariants (H i))[j.val]?.getD [] = (suppliedCovariants i)[j.val]?.getD [] := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem covariants_length (i : Fin 3) : (covariants (H i)).length = 5 := rfl
private theorem supplied_length (i : Fin 3) : (suppliedCovariants i).length = 5 := by
  fin_cases i <;> rfl

theorem source_covariants :
    (fun i => covariants (H i)) = suppliedCovariants := by
  funext i
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 5
  · have hl : j < (covariants (H i)).length := by simpa [covariants_length] using hj
    have hr : j < (suppliedCovariants i).length := by simpa [supplied_length] using hj
    have c := source_covariant i ⟨j,hj⟩
    change (covariants (H i))[j]?.getD [] = (suppliedCovariants i)[j]?.getD [] at c
    rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at c ⊢
    exact congrArg some c
  · have hg := Nat.le_of_not_gt hj
    rw [List.getElem?_eq_none (l := covariants (H i)) (i := j)
          (by simpa [covariants_length] using hg),
      List.getElem?_eq_none (l := suppliedCovariants i) (i := j)
          (by simpa [supplied_length] using hg)]

/-- At the recorded anchor and dual argument the signed trace from
the source covariants has the coefficients of the stated multiple of γ. -/
theorem fisher_yan_gamma_coefficients :
    (∀ j, (partitionRow (fun i => covariants (H i)) suppliedFactors j).1 = true) ∧
    traceCoefficients (fun i => covariants (H i)) suppliedFactors = scaledGammaCoefficients := by
  rw [source_covariants]
  exact certified_trace

#print axioms source_covariant
#print axioms source_covariants
#print axioms fisher_yan_gamma_coefficients

end MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan.GammaFormula
