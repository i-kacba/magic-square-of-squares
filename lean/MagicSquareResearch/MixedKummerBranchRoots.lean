import MagicSquareResearch.MixedKummerNorm

/-! Recover the rational branch square root from the quartic coordinate. -/
namespace MagicSquareCenter.MixedKummerNorm
open Polynomial MixedQuarticOrder MixedKummerReal
noncomputable section

/-- Without a zero abscissa, the product of the closed-point evaluations is
the signed constant coefficient of the entire monic polynomial. -/
theorem alpha_of_constant_ne {u : ℚ[X]} (M : u.Monic) (N : u.eval 0≠0) :
    alpha u=(-1:ℚ)^u.natDegree*u.eval 0 := by
  classical
  let factors := UniqueFactorizationMonoid.normalizedFactors u
  have E : factors.prod=u := by
    simpa [factors,M.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors u
  have prod (s : Multiset ℚ[X]) (h : s.prod.eval 0≠0) :
      (s.map factorAlpha).prod=(-1:ℚ)^s.prod.natDegree*s.prod.eval 0 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons f s ih =>
      rw [Multiset.prod_cons,eval_mul] at h
      obtain ⟨f0,s0⟩ := mul_ne_zero_iff.mp h
      have fn : f≠0 := by rintro rfl; simp at f0
      have sn : s.prod≠0 := by intro z; simp [z] at s0
      rw [Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,ih s0,natDegree_mul fn sn,
        eval_mul,pow_add,factorAlpha,coeff_zero_eq_eval_zero,if_neg f0]
      ring
  simpa only [E,alpha,factors] using prod factors (E ▸ N)

private theorem norm_nonzero {u : ℚ[X]} (M : u.Monic) (deg : u.natDegree<4) :
    Algebra.norm ℚ (mumfordValue u)≠0 := by
  apply Algebra.norm_ne_zero_iff.mpr
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  exact AdjoinRoot.mk_ne_zero_of_natDegree_lt (poly_monic ℚ) M.ne_zero (by rwa [poly_natDegree])

/-- Both finite branch orbits now have the square roots required by the
explicit halving construction, including zero at a branch in the support. -/
theorem branch_roots {u v : ℚ[X]} (M : u.Monic) (deg : u.natDegree≤2)
    (divides : u∣curve ℚ-v^2) (square : IsSquare (mumfordValue u)) :
    ∃ (s : ℚ) (r : K), s^2=(-1:ℚ)^u.natDegree*u.eval 0 ∧
      r^2=(-1:K)^u.natDegree*aeval theta u := by
  obtain ⟨r,R⟩ := square.exists_sq
  have nr : IsSquare (Algebra.norm ℚ (mumfordValue u)) :=
    (isSquare_iff_exists_sq _).mpr ⟨Algebra.norm ℚ r,by rw [R,map_pow]⟩
  have H := (mumford_norm_relation M divides).2.2
  have n := norm_nonzero M (by omega : u.natDegree<4)
  have S : IsSquare (alpha u) := by simpa [n] using H.div nr
  have raw : IsSquare ((-1:ℚ)^u.natDegree*u.eval 0) := by
    by_cases h : u.eval 0=0
    · simp [h]
    · rwa [←alpha_of_constant_ne M h]
  obtain ⟨s,Z⟩ := raw.exists_sq
  exact ⟨s,r,Z.symm,R.symm.trans (mumfordValue_eq_aeval _)⟩

#print axioms branch_roots
end
end MagicSquareCenter.MixedKummerNorm
