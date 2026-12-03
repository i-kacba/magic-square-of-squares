import MagicSquareResearch.Edge01SelmerRankHalfNormalize

/-! The ordinate guard and normalized sheet in the actual Edge01 chart. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel Edge01Abel.Cantor Polynomial
open scoped Classical
noncomputable section

private theorem curve_eval_zero {x : ℚ} (h : curve.eval x=0) : x=0 := by
  rw [curve_factorization] at h
  simp only [uA,uB,eval_mul,eval_C,eval_X,eval_sub,eval_pow] at h
  rcases mul_eq_zero.mp h with h₁|h₂
  · exact (mul_eq_zero.mp h₁).resolve_left (by norm_num)
  · rcases mul_eq_zero.mp h₂ with hA|hB
    · exact ((by decide +kernel : ¬IsSquare (21/20:ℚ))
        ((isSquare_iff_exists_sq _).mpr ⟨x,(sub_eq_zero.mp hA).symm⟩)).elim
    · exact ((by decide +kernel : ¬IsSquare (80/77:ℚ))
        ((isSquare_iff_exists_sq _).mpr ⟨x,(sub_eq_zero.mp hB).symm⟩)).elim

private theorem quad_expansion {u : ℚ[X]} (M : u.Monic) (du : u.natDegree=2) :
    u=X^2+C (u.coeff 1)*X+C (u.coeff 0) := by
  have C2 : u.coeff 2=1 := du ▸ M.coeff_natDegree
  have E := as_sum_range_C_mul_X_pow' u (show u.natDegree<3 by omega)
  simpa [Finset.sum_range_succ,C2,add_comm,add_assoc,add_left_comm] using E

private theorem eval_zero_of_dvd {p q : ℚ[X]} (h : p∣q) {x : ℚ} (z : p.eval x=0) :
    q.eval x=0 := by
  obtain ⟨r,H⟩ := h
  rw [H,eval_mul,z,zero_mul]

/-- Every squarefree monic quadratic divisor of the actual quintic has
negative constant coefficient. The only possible split divisor would be
the repeated rational branch abscissa at zero. -/
theorem quadratic_ordinate_nonzero_mod (A : Chart) (du : A.u.natDegree=2)
    (sign : 0≤A.u.coeff 0) (sep : ∀ a : ℚ, A.u≠(X-C a)^2) :
    ¬A.u∣A.v := by
  intro hv
  have H : A.u∣curve := by
    conv_rhs => rw [show curve=(curve-A.v^2)+A.v^2 by ring]
    exact dvd_add A.valid (dvd_pow hv (by decide : 2≠0))
  by_cases ir : Irreducible A.u
  · have pp : Prime A.u := ir.prime
    rw [curve_factorization] at H
    rcases pp.dvd_or_dvd H with L|R
    · rcases pp.dvd_or_dvd L with div|div
      · have d := natDegree_le_of_dvd div (C_ne_zero.mpr (by norm_num : (4620:ℚ)≠0))
        rw [du,natDegree_C] at d
        omega
      · have d := natDegree_le_of_dvd div X_ne_zero
        rw [du,natDegree_X] at d
        omega
    · rcases pp.dvd_or_dvd R with div|div
      · have M : uA.Monic := monic_X_pow_sub_C _ (by decide)
        have eq := eq_of_monic_of_dvd_of_natDegree_le A.monic M div (by rw [du]; simp [uA])
        rw [←eq] at sign
        norm_num [uA,coeff_sub] at sign
      · have M : uB.Monic := monic_X_pow_sub_C _ (by decide)
        have eq := eq_of_monic_of_dvd_of_natDegree_le A.monic M div (by rw [du]; simp [uB])
        rw [←eq] at sign
        norm_num [uB,coeff_sub] at sign
  · obtain ⟨r,s,Er,Es⟩ := (A.monic.not_irreducible_iff_exists_add_mul_eq_coeff du).mp ir
    have form : A.u=(X+C r)*(X+C s) := by
      rw [quad_expansion A.monic du,Er,Es,map_mul,map_add]
      ring
    have r0 : -r=0 := by
      apply curve_eval_zero (eval_zero_of_dvd H ?_)
      rw [form]
      simp
    have s0 : -s=0 := by
      apply curve_eval_zero (eval_zero_of_dvd H ?_)
      rw [form]
      simp
    apply sep 0
    rw [form,neg_eq_zero.mp r0,neg_eq_zero.mp s0]
    simp [pow_two]

/-- Normalize the raw norm in the chart's exact coordinates. The output
has the form required by `chart_half_of_polynomial` with scalar `-1`. -/
theorem normalize_quadratic_chart_norm (A : Chart) (du : A.u.natDegree=2)
    (sign : 0≤A.u.coeff 0) (sep : ∀ a : ℚ, A.u≠(X-C a)^2)
    {W₀ S₀ : ℚ[X]} {n : ℚ} (n0 : n≠0) (eq : W₀^2-A.u*S₀^2=C n*curve) :
    ∃ W S : ℚ[X], S≠0 ∧ curve-W^2=C (-1:ℚ)*A.u*S^2 ∧ A.u∣W-A.v := by
  have odd : Odd curve.natDegree := by rw [show curve.natDegree=5 from curve_degree]; decide
  obtain ⟨W,S,S0,H,sheet⟩ := normalize_quadratic_norm A.monic du sep
    (quadratic_ordinate_nonzero_mod A du sign sep) A.valid odd n0 eq
  refine ⟨W,S,S0,?_,sheet⟩
  simp only [map_neg,map_one,neg_one_mul]
  linear_combination -H

#print axioms quadratic_ordinate_nonzero_mod
#print axioms normalize_quadratic_chart_norm

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
