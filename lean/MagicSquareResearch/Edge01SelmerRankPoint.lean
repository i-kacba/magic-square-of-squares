import MagicSquareResearch.Edge01SelmerRankMap

/-! The regularized Z - θ formula for actual rational point charts. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel Edge01Abel.Cantor Polynomial
open scoped Classical
noncomputable section

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- At the branch point the reciprocal derivative represents the same
square class as the derivative. At all other points the value is Z - θ. -/
theorem chart_kummer_linear (θ : K) (x : ℚ) (A : Chart)
    (ax : A.u=X-C x) :
    let z := algebraMap ℚ K (4620*x)
    chartKummerValue θ A =
      if θ=z then (((monicModel ℚ).map (algebraMap ℚ K)).derivative.eval θ)⁻¹ else z-θ := by
  let z := algebraMap ℚ K (4620*x)
  let c := algebraMap ℚ K (4620:ℚ)⁻¹
  let f := (monicModel ℚ).map (algebraMap ℚ K)
  have S : scaledPolynomial (X-C x)=C ((4620:ℚ)⁻¹)*(X-C (4620*x)) := by
    rw [map_sub,scaled_X,scaled_C,mul_sub,←map_mul]
    rw [←mul_assoc,inv_mul_cancel₀ (by norm_num : (4620:ℚ)≠0),one_mul]
  have E : (scaledPolynomial A.u).map (algebraMap ℚ K)=C c*(X-C z) := by
    rw [ax,S,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  have cn : c≠0 := by
    simpa only [c,map_zero] using
      (algebraMap ℚ K).injective.ne (by norm_num : (4620:ℚ)⁻¹≠0)
  have unit : kummerBranchValue f θ (C c)=1 := by
    simp [kummerBranchValue,branchValue,signedHead,natTrailingDegree_C,trailingCoeff,cn]
  change kummerBranchValue f θ ((scaledPolynomial A.u).map (algebraMap ℚ K)) =
    if θ=z then (f.derivative.eval θ)⁻¹ else z-θ
  rw [E,kummerBranchValue_mul _ _ (C_ne_zero.mpr cn) (X_sub_C_ne_zero z),unit,one_mul]
  by_cases h : θ=z
  · rw [←h,if_pos rfl]
    have T : taylor θ (X-C θ)=X := by simp
    simp [kummerBranchValue,branchValue,signedHead,T,trailingCoeff]
  · rw [if_neg h,kummerBranchValue_of_eval_ne_zero _ _ (monic_X_sub_C z)]
    · simp [eval_sub] <;> ring
    · simpa [eval_sub] using sub_ne_zero.mpr h

#print axioms chart_kummer_linear

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
