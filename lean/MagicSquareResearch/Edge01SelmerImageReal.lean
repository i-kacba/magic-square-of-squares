import MagicSquareResearch.Edge01SelmerImageRealGeometry
import MagicSquareResearch.Edge01SelmerImageNormRows

/-! Transport of the real sign conditions to the three components of the
actual étale class map, with both real embeddings of each quadratic field. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImageReal

open Polynomial Edge01Abel Edge01Abel.Cantor Edge01SelmerRank Edge01SquareDisk
open Edge01SelmerImageNorm (thetaA thetaB branch_roots model_map pairValue)
open MagicSquareCenter.MixedDyadicDivisors (SquareClasses squareClass)
noncomputable section

private theorem trailing_map {K L : Type*} [Field K] [Field L] (i : K →+* L)
    (p : K[X]) : (p.map i).natTrailingDegree=p.natTrailingDegree := by
  by_cases pn : p=0
  · simp [pn]
  let q := p.map i
  have qn : q≠0 := (Polynomial.map_eq_zero_iff i.injective).not.mpr pn
  apply le_antisymm
  · apply natTrailingDegree_le_of_ne_zero
    rw [coeff_map]
    exact (_root_.map_ne_zero i).mpr (coeff_natTrailingDegree_ne_zero.mpr pn)
  · apply natTrailingDegree_le_of_ne_zero
    intro z
    have H := coeff_natTrailingDegree_ne_zero.mpr qn
    change (p.map i).coeff q.natTrailingDegree≠0 at H
    rw [coeff_map,z,map_zero] at H
    exact H rfl

private theorem map_kummer {K L : Type*} [Field K] [Field L] (i : K →+* L)
    (θ : K) (f p : K[X]) :
    i (kummerBranchValue f θ p)=kummerBranchValue (f.map i) (i θ) (p.map i) := by
  have E : (f.map i).derivative.eval (i θ)=i (f.derivative.eval θ) := by
    rw [derivative_map,eval_map,eval₂_at_apply]
  simp only [kummerBranchValue,branchValue,signedHead,map_div₀,map_mul,map_pow,map_neg,map_inv₀,
    map_one,←map_taylor,E,leadingCoeff_map_of_injective i.injective,
    natDegree_map_eq_of_injective i.injective,trailing_map,trailingCoeff,coeff_map]

private theorem chart_embedding {K : Type*} [Field K] [Algebra ℚ K]
    (i : K →ₐ[ℚ] ℝ) (θ : K) (A : Chart) :
    i (chartKummerValue θ A)=chartKummerValue (i θ) A := by
  let j := i.toRingHom
  let k := algebraMap ℚ K
  let p := scaledPolynomial A.u
  have C : j.comp k=algebraMap ℚ ℝ := RingHom.ext fun q => i.commutes q
  change j (kummerBranchValue ((monicModel ℚ).map k) θ (p.map k))=
    kummerBranchValue ((monicModel ℚ).map (algebraMap ℚ ℝ)) (j θ) (p.map (algebraMap ℚ ℝ))
  rw [map_kummer,Polynomial.map_map,Polynomial.map_map,C]

theorem chart_allowed (A : Chart) :
    Allowed (fun i => chartKummerValue (roots i) A) := by
  let u := scaledPolynomial A.u
  let w := scaledPolynomial A.v
  let v := C ((4620:ℚ)^2)*w
  have D : u ∣ monicModel ℚ-v^2 := by
    obtain ⟨r,hr⟩ := A.valid
    change curvePolynomial ℚ-A.v^2=A.u*r at hr
    have H := congrArg scaledPolynomial hr
    simp only [map_sub,map_pow,map_mul] at H
    have E : monicModel ℚ-v^2=C ((4620:ℚ)^4)*(scaledPolynomial (curvePolynomial ℚ)-w^2) := by
      rw [scaled_curve]
      simp only [v,mul_pow,←C_pow,←pow_mul,mul_sub]
    rw [E,show scaledPolynomial (curvePolynomial ℚ)-w^2=u*scaledPolynomial r from H]
    exact ⟨C ((4620:ℚ)^4)*scaledPolynomial r, by ring⟩
  let j := algebraMap ℚ ℝ
  have un : u.map j≠0 := by
    intro E
    apply A.monic.ne_zero
    apply scaledPolynomial.injective
    rw [map_zero]
    exact (Polynomial.map_eq_zero_iff j.injective).mp E
  have H : u.map j ∣ monicModel ℝ-(v.map j)^2 := by
    obtain ⟨r,hr⟩ := D
    refine ⟨r.map j,?_⟩
    have M : (monicModel ℚ).map j=monicModel ℝ := model_map ℝ
    simpa only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,M] using
      congrArg (Polynomial.map j) hr
  change Allowed (fun i => kummerBranchValue ((monicModel ℚ).map j) (roots i) (u.map j))
  rw [show (monicModel ℚ).map j=monicModel ℝ from model_map ℝ]
  exact polynomial_allowed un H

private theorem generator_minpoly (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) :
    minpoly ℚ (quadraticPowerBasis n).gen=X^2-C (n:ℚ) := by
  have H := quadratic_branch_charpoly n nsq 1 one_ne_zero
  rw [map_one,one_mul] at H
  change (Algebra.leftMulMatrix (quadraticPowerBasis n).basis (quadraticPowerBasis n).gen).charpoly=_ at H
  rw [charpoly_leftMulMatrix] at H
  simpa only [one_pow,one_mul] using H

def positiveEmbedding (n : ℕ) : QuadraticField n →ₐ[ℚ] ℝ :=
  IntermediateField.val _

def negativeEmbedding (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) : QuadraticField n →ₐ[ℚ] ℝ :=
  (quadraticPowerBasis n).lift (-Real.sqrt n) (by
    rw [generator_minpoly n nsq]
    simp [Real.sq_sqrt (Nat.cast_nonneg n)])

theorem positive_generator (n : ℕ) : positiveEmbedding n (quadraticGenerator n)=Real.sqrt n := rfl

theorem negative_generator (n : ℕ) (nsq : ¬IsSquare (n:ℚ)) :
    negativeEmbedding n nsq (quadraticGenerator n)= -Real.sqrt n := by
  exact PowerBasis.lift_gen _ _ _

theorem nsqA : ¬IsSquare (105:ℚ) := by decide +kernel
theorem nsqB : ¬IsSquare (385:ℚ) := by decide +kernel

private theorem a_positive : positiveEmbedding 105 thetaA=big := by
  change positiveEmbedding 105 (algebraMap ℚ _ 462*quadraticGenerator 105)=_
  rw [map_mul,positive_generator,AlgHom.commutes,map_ofNat]
  norm_num [big,small]
private theorem b_positive : positiveEmbedding 385 thetaB=small := by
  change positiveEmbedding 385 (algebraMap ℚ _ 240*quadraticGenerator 385)=_
  rw [map_mul,positive_generator,AlgHom.commutes,map_ofNat]
  norm_num [big,small]
private theorem a_negative : negativeEmbedding 105 nsqA thetaA= -big := by
  change negativeEmbedding 105 nsqA (algebraMap ℚ _ 462*quadraticGenerator 105)=_
  rw [map_mul,negative_generator,AlgHom.commutes,map_ofNat,mul_neg]
  norm_num [big,small]
private theorem b_negative : negativeEmbedding 385 nsqB thetaB= -small := by
  change negativeEmbedding 385 nsqB (algebraMap ℚ _ 240*quadraticGenerator 385)=_
  rw [map_mul,negative_generator,AlgHom.commutes,map_ofNat,mul_neg]
  norm_num [big,small]

private theorem squareclass_sign {K : Type*} [Field K] (i : K →+* ℝ)
    {x y : K} (xn : x≠0) (yn : y≠0) (h : squareClass x xn=squareClass y yn) :
    (0 < i x ↔ 0 < i y) := by
  let a := Units.mk0 x xn
  let b := Units.mk0 y yn
  change ((a : Kˣ ⧸ (powMonoidHom (α:=Kˣ) 2).range))=b at h
  obtain ⟨s,S⟩ := (QuotientGroup.eq_iff_div_mem).mp h
  have E := congrArg (fun u : Kˣ => (u:K)) S
  rw [Units.val_div_eq_div_val] at E
  change (s:K)^2=x/y at E
  have X : x=y*(s:K)^2 := ((div_eq_iff yn).mp E.symm).trans (mul_comm _ _)
  rw [X,map_mul,map_pow]
  exact mul_pos_iff_of_pos_right (sq_pos_of_ne_zero ((_root_.map_ne_zero i).mpr s.ne_zero))

/-- The order on the curve is negative A, negative B, zero, positive B,
positive A. This differs from the packed order of FullTwo. -/
def coordinates (q : ℚ) (u : QuadraticField 105) (w : QuadraticField 385) : Fin 5 → ℝ :=
  ![negativeEmbedding 105 nsqA u,negativeEmbedding 385 nsqB w,
    algebraMap ℚ ℝ q,positiveEmbedding 385 w,positiveEmbedding 105 u]

/-- Every representative of every coordinate of the exact evaluation
has the required real signs. -/
theorem etaleEvaluation_real (G : DivisorClass)
    {q : ℚ} {u : QuadraticField 105} {w : QuadraticField 385}
    (qn : q≠0) (un : u≠0) (wn : w≠0)
    (hq : Additive.ofMul (squareClass q qn)=(etaleEvaluation G).1)
    (hu : Additive.ofMul (squareClass u un)=(etaleEvaluation G).2.1)
    (hw : Additive.ofMul (squareClass w wn)=(etaleEvaluation G).2.2) :
    Allowed (coordinates q u w) := by
  obtain ⟨A,hA⟩ := exists_chart G
  obtain ⟨r₀,rA,rB⟩ := branch_roots
  rw [←hA] at hq hu hw
  change _=branchKummer 0 r₀ (chartClass A) at hq
  change _=branchKummer thetaA rA (chartClass A) at hu
  change _=branchKummer thetaB rB (chartClass A) at hw
  rw [branchKummer_on_chart] at hq hu hw
  have U := chart_allowed A
  have z (i : Fin 5) : coordinates q u w i≠0 := by
    fin_cases i <;> first | exact (_root_.map_ne_zero _).mpr qn | exact (_root_.map_ne_zero _).mpr un |
      exact (_root_.map_ne_zero _).mpr wn
  have eq (i : Fin 5) : 0<coordinates q u w i ↔ 0<chartKummerValue (roots i) A := by
    fin_cases i
    · change 0<negativeEmbedding 105 nsqA u ↔ 0<chartKummerValue (-big) A
      rw [←a_negative,←chart_embedding]
      exact squareclass_sign (negativeEmbedding 105 nsqA).toRingHom un _ (congrArg Additive.toMul hu)
    · change 0<negativeEmbedding 385 nsqB w ↔ 0<chartKummerValue (-small) A
      rw [←b_negative,←chart_embedding]
      exact squareclass_sign (negativeEmbedding 385 nsqB).toRingHom wn _ (congrArg Additive.toMul hw)
    · let i := Algebra.ofId ℚ ℝ
      have E : i (chartKummerValue (0:ℚ) A)=chartKummerValue (0:ℝ) A := by
        simpa only [map_zero] using chart_embedding i (0:ℚ) A
      change 0 < i q ↔ 0<chartKummerValue (0:ℝ) A
      rw [←E]
      exact squareclass_sign i.toRingHom qn _ (congrArg Additive.toMul hq)
    · change 0<positiveEmbedding 385 w ↔ 0<chartKummerValue small A
      rw [←b_positive,←chart_embedding]
      exact squareclass_sign (positiveEmbedding 385).toRingHom wn _ (congrArg Additive.toMul hw)
    · change 0<positiveEmbedding 105 u ↔ 0<chartKummerValue big A
      rw [←a_positive,←chart_embedding]
      exact squareclass_sign (positiveEmbedding 105).toRingHom un _ (congrArg Additive.toMul hu)
  exact ⟨z,(eq 0).mpr U.least,(eq 1).trans (U.lower.trans (eq 2).symm),
    (eq 3).trans (U.upper.trans (eq 4).symm)⟩

#print axioms chart_allowed
#print axioms etaleEvaluation_real
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImageReal

