import MagicSquareResearch.Edge01SelmerRankHalfResidual

/-! The exact square-root inputs to quadratic halving, including common branch factors. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel Edge01Abel.Cantor Polynomial
noncomputable section

def monicAbscissa (A : Chart) : ℚ[X] :=
  let p := scaledPolynomial A.u
  p*C p.leadingCoeff⁻¹

private theorem scaled_ne (A : Chart) : scaledPolynomial A.u≠0 := by
  intro E
  apply A.monic.ne_zero
  apply scaledPolynomial.injective
  rwa [map_zero]

private theorem monicAbscissa_monic (A : Chart) : (monicAbscissa A).Monic :=
  monic_mul_leadingCoeff_inv (scaled_ne A)

private theorem monicAbscissa_degree (A : Chart) :
    (monicAbscissa A).natDegree=A.u.natDegree := by
  let c : ℚ := (4620:ℚ)⁻¹
  have cn : c≠0 := by norm_num [c]
  have dq : (C c*X).natDegree=1 := by rw [natDegree_C_mul cn,natDegree_X]
  change ((scaledPolynomial A.u)*C (scaledPolynomial A.u).leadingCoeff⁻¹).natDegree=_
  rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr (scaled_ne A)))]
  change (A.u.comp (C c*X)).natDegree=_
  rw [natDegree_comp,dq,mul_one]

/-- At each branch abscissa, the vanishing regularized Kummer coordinate
supplies a square root of the raw monic abscissa. A common factor uses zero
as that root, while the actual group homomorphism uses its regularized class. -/
theorem quadratic_square_at_root {K : Type*} [Field K] [Algebra ℚ K] (θ : K)
    (root : ((monicModel ℚ).map (algebraMap ℚ K)).eval θ=0)
    (A : Chart) (d : A.u.natDegree=2)
    (h : branchKummer θ root (chartClass A)=0) :
    IsSquare (((monicAbscissa A).map (algebraMap ℚ K)).eval θ) := by
  let i := algebraMap ℚ K
  let f := (monicModel ℚ).map i
  let p := (scaledPolynomial A.u).map i
  let q := (monicAbscissa A).map i
  let c := i (scaledPolynomial A.u).leadingCoeff⁻¹
  change IsSquare (q.eval θ)
  by_cases en : q.eval θ=0
  · simpa only [en] using (show IsSquare (0:K) from ⟨0,by simp⟩)
  have hc : c≠0 := by
    intro E
    apply inv_ne_zero (leadingCoeff_ne_zero.mpr (scaled_ne A))
    apply i.injective
    rwa [map_zero]
  have pn : p≠0 := by
    intro E
    exact scaled_ne A ((Polynomial.map_eq_zero_iff i.injective).mp E)
  have Q : q=p*C c := by simp [q,p,c,monicAbscissa,Polynomial.map_mul,Polynomial.map_C]
  have val_c : kummerBranchValue f θ (C c)=1 := by
    simp [kummerBranchValue,branchValue,signedHead,natTrailingDegree_C,trailingCoeff,hc]
  have val_q : kummerBranchValue f θ q=chartKummerValue θ A := by
    rw [Q,kummerBranchValue_mul _ _ pn (C_ne_zero.mpr hc),val_c,mul_one]
    rfl
  have qM : q.Monic := (monicAbscissa_monic A).map i
  have qd : q.natDegree=2 := by
    dsimp [q]
    rw [natDegree_map_eq_of_injective i.injective,monicAbscissa_degree,d]
  have H := branchKummer_on_chart θ root A
  rw [h] at H
  have k := squareClass_square _ H.symm
  rw [←val_q,kummerBranchValue_of_eval_ne_zero f θ qM en,qd,neg_one_sq,one_mul] at k
  exact k

private def thetaA : QuadraticField 105 := 462*quadraticGenerator 105
private def thetaB : QuadraticField 385 := 240*quadraticGenerator 385

def QuadraticRootSquares (A : Chart) : Prop :=
  IsSquare ((monicAbscissa A).eval 0) ∧
  IsSquare (((monicAbscissa A).map (algebraMap ℚ (QuadraticField 105))).eval thetaA) ∧
  IsSquare (((monicAbscissa A).map (algebraMap ℚ (QuadraticField 385))).eval thetaB)

private theorem modelMap (K : Type*) [Field K] [Algebra ℚ K] :
    (monicModel ℚ).map (algebraMap ℚ K)=monicModel K := by
  simp [monicModel,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow]

theorem quadratic_root_squares (A : Chart) (d : A.u.natDegree=2)
    (h : etaleEvaluation (chartClass A)=0) : QuadraticRootSquares A := by
  have genSq (n : ℕ) : quadraticGenerator n^2=(n:QuadraticField n) := by
    apply Subtype.ext
    exact Real.sq_sqrt (Nat.cast_nonneg n)
  have R₀ : ((monicModel ℚ).map (algebraMap ℚ ℚ)).eval 0=0 := by simp [monicModel]
  have R₁ : ((monicModel ℚ).map (algebraMap ℚ (QuadraticField 105))).eval thetaA=0 := by
    rw [modelMap (QuadraticField 105)]
    simp [thetaA,monicModel,mul_pow,genSq]
  have R₂ : ((monicModel ℚ).map (algebraMap ℚ (QuadraticField 385))).eval thetaB=0 := by
    rw [modelMap (QuadraticField 385)]
    simp [thetaB,monicModel,mul_pow,genSq]
  refine ⟨?_,quadratic_square_at_root thetaA R₁ A d
    (congrArg (fun v : EtaleSquareClasses => v.2.1) h),
    quadratic_square_at_root thetaB R₂ A d (congrArg (fun v : EtaleSquareClasses => v.2.2) h)⟩
  have K := quadratic_square_at_root (0:ℚ) R₀ A d (congrArg Prod.fst h)
  simpa only [Algebra.algebraMap_self,Polynomial.map_id] using K

/-- It suffices to construct the quadratic polynomial factorization with
the specified sheet. Its inputs are exact raw branch squares and the chart data. -/
theorem halving_of_quadratic_polynomial
    (reconstruct : ∀ A : Chart, A.u.natDegree=2 → 0≤A.u.coeff 0 →
      (∀ a : ℚ, A.u≠(X-C a)^2) → QuadraticRootSquares A →
      ∃ (W S : ℚ[X]) (c : ℚ), c≠0 ∧ S≠0 ∧
        curve-W^2=C c*A.u*S^2 ∧ A.u∣W-A.v)
    (G : DivisorClass) (hG : etaleEvaluation G=0) :
    ∃ B : DivisorClass, 2 • B=G := by
  apply halving_of_quadratic_charts _ G hG
  intro A d sign unrepeated h
  obtain ⟨W,S,c,cn,sn,E,cong⟩ :=
    reconstruct A d sign unrepeated (quadratic_root_squares A d h)
  exact chart_half_of_polynomial A cn sn E cong

#print axioms quadratic_square_at_root
#print axioms quadratic_root_squares
#print axioms halving_of_quadratic_polynomial

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
