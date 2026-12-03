import MagicSquareResearch.Edge01SelmerRankHalfNorm

/-! Transport the raw norm to the original chart coordinates. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel Edge01Abel.Cantor Polynomial
noncomputable section

private abbrev r : ℚ := 4620
private abbrev unscale := scaledPolynomial.symm

private theorem rn : r≠0 := by norm_num

private theorem unscale_C (a : ℚ) : unscale (C a)=C a := by
  conv_lhs => rw [←scaled_C a]
  exact scaledPolynomial.symm_apply_apply _

private theorem unscale_X : unscale X=C r*X := X_comp

private theorem unscale_curve : unscale (monicModel ℚ)=C (r^4)*curve := by
  rw [scaled_curve]
  change unscale (C (r^4)*scaledPolynomial curve)=_
  rw [map_mul,unscale_C,scaledPolynomial.symm_apply_apply]

private theorem mapped_abscissa_properties (A : Chart) (d : A.u.natDegree=2) :
    (monicAbscissa A).Monic ∧ (monicAbscissa A).natDegree=2 ∧
      unscale (monicAbscissa A)=C (r^2)*A.u := by
  let q : ℚ[X] := C r⁻¹*X
  let p := scaledPolynomial A.u
  have qd : q.natDegree=1 := by rw [natDegree_C_mul (inv_ne_zero rn),natDegree_X]
  have dp : p.natDegree=2 := by
    change (A.u.comp q).natDegree=2
    rw [natDegree_comp,d,qd,mul_one]
  have lc : p.leadingCoeff=(r⁻¹)^2 := by
    change (A.u.comp q).leadingCoeff=_
    rw [leadingCoeff_comp (qd.trans_ne (by decide)),A.monic.leadingCoeff,
      one_mul,d,show q.leadingCoeff=r⁻¹ by simp [q,leadingCoeff_mul]]
  have pn : p≠0 := by intro H; rw [H,natDegree_zero] at dp; contradiction
  refine ⟨monic_mul_leadingCoeff_inv pn,?_,?_⟩
  · change (p*C p.leadingCoeff⁻¹).natDegree=2
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr pn)),dp]
  · change unscale (p*C p.leadingCoeff⁻¹)=_
    rw [map_mul,unscale_C,lc,←inv_pow,inv_inv]
    change unscale (scaledPolynomial A.u)*C (r^2)=_
    rw [scaledPolynomial.symm_apply_apply,mul_comm]

private theorem monic_quadratic_form {p : ℚ[X]} (M : p.Monic) (d : p.natDegree=2) :
    p=(X+C (p.coeff 1/2))^2-C ((p.coeff 1/2)^2-p.coeff 0) := by
  have c₂ : p.coeff 2=1 := by rw [←d,coeff_natDegree,M.leadingCoeff]
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow,d]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,pow_zero,pow_one,
    Nat.reduceAdd,c₂,C_1,one_mul,mul_one]
  apply Polynomial.funext
  intro t
  simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

private theorem discriminant_ne (A : Chart) (l D : ℚ)
    (U : monicAbscissa A=(X+C l)^2-C D)
    (E : unscale (monicAbscissa A)=C (r^2)*A.u)
    (unrepeated : ∀ a : ℚ, A.u≠(X-C a)^2) : D≠0 := by
  intro dz
  have h := congrArg unscale U
  rw [E,map_sub unscale,map_pow unscale (X+C l) 2,map_add unscale X (C l),
    unscale_X,unscale_C l,unscale_C D,dz,C_0,sub_zero] at h
  have Q : C r*X+C l=C r*(X-C (-l/r)) := by
    rw [mul_sub,←C_mul,neg_div,mul_neg,mul_div_cancel₀ _ rn,map_neg,sub_neg_eq_add]
  rw [Q,mul_pow,←C_pow] at h
  exact unrepeated (-l/r) (mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ rn)) h)

/-- The raw conic norm in the exact affine chart coordinates.
The normalizing scalar and the ordinate congruence are subsequent steps. -/
theorem raw_norm_for_chart (A : Chart) (d : A.u.natDegree=2)
    (unrepeated : ∀ a : ℚ, A.u≠(X-C a)^2) (roots : QuadraticRootSquares A) :
    ∃ W S : ℚ[X], ∃ n : ℚ, n≠0 ∧ W^2-A.u*S^2=C n*curve := by
  obtain ⟨M,dp,E⟩ := mapped_abscissa_properties A d
  let l := (monicAbscissa A).coeff 1/2
  let D := l^2-(monicAbscissa A).coeff 0
  have U : monicAbscissa A=(X+C l)^2-C D := monic_quadratic_form M dp
  have dn := discriminant_ne A l D U E unrepeated
  obtain ⟨s₀,hs₀⟩ := roots.1.exists_sq
  obtain ⟨sA,hsA⟩ := roots.2.1.exists_sq
  obtain ⟨sB,hsB⟩ := roots.2.2.exists_sq
  have e₀ : s₀^2=l^2-D := by
    have H := hs₀.symm
    rw [U] at H
    simpa using H
  have eA : sA^2=((462:QuadraticField 105)*quadraticGenerator 105+algebraMap ℚ _ l)^2-
      algebraMap ℚ _ D := by
    have H := hsA.symm
    change sA^2=((monicAbscissa A).map (algebraMap ℚ (QuadraticField 105))).eval
      ((462:QuadraticField 105)*quadraticGenerator 105) at H
    rw [U] at H
    simpa using H
  have eB : sB^2=((240:QuadraticField 385)*quadraticGenerator 385+algebraMap ℚ _ l)^2-
      algebraMap ℚ _ D := by
    have H := hsB.symm
    change sB^2=((monicAbscissa A).map (algebraMap ℚ (QuadraticField 385))).eval
      ((240:QuadraticField 385)*quadraticGenerator 385) at H
    rw [U] at H
    simpa using H
  obtain ⟨W,S,n,hn,H⟩ := raw_quadratic_norm dn e₀ (by simpa only [normThetaA,map_ofNat] using eA)
    (by simpa only [normThetaB,map_ofNat] using eB)
  rw [←U] at H
  have K := congrArg unscale H
  rw [map_sub,map_pow,map_mul,map_pow,E,map_mul,unscale_C,unscale_curve] at K
  refine ⟨unscale W,C r*unscale S,n*r^4,mul_ne_zero hn (pow_ne_zero _ rn),?_⟩
  rw [map_mul,mul_pow,←C_pow]
  linear_combination K

#print axioms raw_norm_for_chart

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
