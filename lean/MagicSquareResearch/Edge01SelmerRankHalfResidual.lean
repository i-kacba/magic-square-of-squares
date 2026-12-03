import MagicSquareResearch.Edge01SelmerRankHalfField
import MagicSquareResearch.Edge01SelmerRankTorsion

/-! The exact remaining family in the halving criterion. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel Edge01Abel.Cantor Polynomial
noncomputable section

/-- A quadratic chart with a negative constant coefficient has a
negative rational Kummer value. This covers the two quadratic branch
divisors on Edge01. -/
theorem quadratic_negative_not_kernel (A : Chart) (d : A.u.natDegree=2)
    (negative : A.u.coeff 0<0) :
    etaleEvaluation (chartClass A)≠0 := by
  intro h
  have root : ((monicModel ℚ).map (algebraMap ℚ ℚ)).eval 0=0 := by simp [monicModel]
  have h₀ : branchKummer (0:ℚ) root (chartClass A)=0 := congrArg Prod.fst h
  have H := branchKummer_on_chart (0:ℚ) root A
  rw [h₀] at H
  have k := squareClass_square _ H.symm
  let c : ℚ := (4620:ℚ)⁻¹
  let q := C c*X
  let p := A.u.comp q
  have cn : c≠0 := by norm_num [c]
  have dq : q.natDegree=1 := by rw [natDegree_C_mul cn,natDegree_X]
  have dp : p.natDegree=2 := by rw [show p=A.u.comp q from rfl,natDegree_comp,d,dq,mul_one]
  have lc : p.leadingCoeff=c^2 := by
    change (A.u.comp q).leadingCoeff=_
    rw [leadingCoeff_comp (dq.trans_ne (by decide)),A.monic.leadingCoeff,
      one_mul,d,show q.leadingCoeff=c by simp [q,leadingCoeff_mul]]
  have E : p.eval 0=A.u.coeff 0 := by
    simp [p,q,eval_comp,coeff_zero_eq_eval_zero]
  have en : p.eval 0≠0 := E.trans_ne negative.ne
  have en₀ : p.coeff 0≠0 := by rwa [coeff_zero_eq_eval_zero]
  have V : chartKummerValue (0:ℚ) A<0 := by
    change kummerBranchValue ((monicModel ℚ).map (algebraMap ℚ ℚ)) 0
      ((scaledPolynomial A.u).map (algebraMap ℚ ℚ))<0
    simp only [Algebra.algebraMap_self,Polynomial.map_id]
    change kummerBranchValue (monicModel ℚ) 0 p<0
    unfold kummerBranchValue branchValue signedHead
    dsimp only
    rw [taylor_zero,trailingCoeff_eq_coeff_zero en₀]
    have td : p.natTrailingDegree=0 :=
      Nat.eq_zero_of_le_zero (natTrailingDegree_le_of_ne_zero en₀)
    rw [td,pow_zero,mul_one,dp,lc,show (-1:ℚ)^2=1 by norm_num,one_mul,
      coeff_zero_eq_eval_zero,E]
    exact div_neg_of_neg_of_pos negative (sq_pos_of_ne_zero cn)
  obtain ⟨r,er⟩ := k.exists_sq
  rw [er] at V
  exact (not_lt_of_ge (sq_nonneg _)) V

theorem quadratic_branchA_not_kernel : etaleEvaluation torsionA≠0 := by
  apply quadratic_negative_not_kernel chartA
  · change uA.natDegree=2
    simp [uA]
  · change uA.coeff 0<0
    norm_num [uA,coeff_sub]

theorem quadratic_branchB_not_kernel : etaleEvaluation torsionB≠0 := by
  apply quadratic_negative_not_kernel chartB
  · change uB.natDegree=2
    simp [uB]
  · change uB.coeff 0<0
    norm_num [uB,coeff_sub]

/-- Every class reduces to a chart of degree at most two. The remaining
halving problem is the degree-two family with nonnegative constant term
and no repeated rational abscissa. -/
theorem halving_of_quadratic_charts
    (quadratic : ∀ A : Chart, A.u.natDegree=2 → 0≤A.u.coeff 0 →
      (∀ a : ℚ, A.u≠(X-C a)^2) → etaleEvaluation (chartClass A)=0 →
      ∃ B : Chart, 2 • chartClass B=chartClass A)
    (G : DivisorClass) (hG : etaleEvaluation G=0) :
    ∃ B : DivisorClass, 2 • B=G := by
  obtain ⟨A,hA,dA⟩ := exists_small_chart G
  have h : etaleEvaluation (chartClass A)=0 := hA ▸ hG
  by_cases dz : A.u.natDegree=0
  · exact ⟨0,by rw [nsmul_zero,←hA,chart_degree_zero dz]⟩
  have out : ∃ B : Chart, 2 • chartClass B=chartClass A := by
    by_cases dl : A.u.natDegree=1
    · exact linear_chart_half A dl h
    have dt : A.u.natDegree=2 := by omega
    by_cases neg : A.u.coeff 0<0
    · exact (quadratic_negative_not_kernel A dt neg h).elim
    by_cases rep : ∃ a : ℚ, A.u=(X-C a)^2
    · obtain ⟨a,E⟩ := rep
      exact repeated_chart_half A a E
    exact quadratic A dt (le_of_not_gt neg) (fun a e => rep ⟨a,e⟩) h
  obtain ⟨B,hB⟩ := out
  exact ⟨chartClass B,hB.trans hA⟩

#print axioms quadratic_negative_not_kernel
#print axioms quadratic_branchA_not_kernel
#print axioms quadratic_branchB_not_kernel
#print axioms halving_of_quadratic_charts

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
