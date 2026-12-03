import MagicSquareResearch.Edge01SelmerImageNormFactors

/-! The field norms of the two quadratic components, combined with the
rational component, kill the image of the exact affine divisor-class map. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImageNorm

open Polynomial UniqueFactorizationMonoid Edge01Abel Edge01Abel.Cantor
  Edge01SelmerRank Edge01SquareDisk
open MagicSquareCenter.MixedDyadicDivisors (SquareClasses squareClass class_remove_square)
noncomputable section

private theorem kummer_mul {K : Type*} [Field K] [Algebra ℚ K] (θ : K)
    {p q : ℚ[X]} (pn : p≠0) (qn : q≠0) :
    Kummer θ (p*q)=Kummer θ p*Kummer θ q := by
  unfold Kummer
  rw [Polynomial.map_mul,kummerBranchValue_mul]
  · exact (Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective).not.mpr pn
  · exact (Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective).not.mpr qn

private theorem normValue_mul {p q : ℚ[X]} (pn : p≠0) (qn : q≠0) :
    normValue (p*q)=normValue p*normValue q := by
  simp only [normValue,kummer_mul _ pn qn,map_mul]
  ring

private theorem kummer_C {K : Type*} [Field K] [Algebra ℚ K] (θ : K) {c : ℚ} (cn : c≠0) :
    Kummer θ (C c)=1 := by
  have n : (c:K)≠0 := by simpa using (map_ne_zero (algebraMap ℚ K)).mpr cn
  simp [Kummer,kummerBranchValue,branchValue,signedHead,natTrailingDegree_C,trailingCoeff,n]

private theorem normValue_C {c : ℚ} (cn : c≠0) : normValue (C c)=1 := by
  simp only [normValue,kummer_C _ cn,map_one,mul_one]

/-- Abelian multiplication of the regularized values includes multiplicities
and allows the leading coefficient introduced by this change of model. -/
theorem polynomial_norm_square {u v : ℚ[X]} (un : u≠0) (D : u ∣ F-v^2) :
    IsSquare (normValue u) := by
  classical
  let factors := normalizedFactors u
  have E : C u.leadingCoeff*factors.prod=u := leadingCoeff_mul_prod_normalizedFactors u
  have each (f : ℚ[X]) (hf : f∈factors) : f≠0 ∧ IsSquare (normValue f) := by
    obtain ⟨I,M,H⟩ := (Polynomial.mem_normalizedFactors_iff un).mp hf
    exact ⟨I.ne_zero,factor_norm_square I M (H.trans D)⟩
  have all (s : Multiset ℚ[X]) (hs : ∀ f ∈ s, f≠0 ∧ IsSquare (normValue f)) :
      s.prod≠0 ∧ IsSquare (normValue s.prod) := by
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.prod_zero]
      refine ⟨one_ne_zero,?_⟩
      rw [←C_1,normValue_C one_ne_zero]
      exact ⟨1,by simp⟩
    | cons f s ih =>
      obtain ⟨fn,hf⟩ := hs f (Multiset.mem_cons_self _ _)
      obtain ⟨sn,hh⟩ := ih (fun g hg => hs g (Multiset.mem_cons_of_mem hg))
      rw [Multiset.prod_cons,normValue_mul fn sn]
      exact ⟨mul_ne_zero fn sn,hf.mul hh⟩
  obtain ⟨pn,V⟩ := all factors each
  have cn := leadingCoeff_ne_zero.mpr un
  rw [←E,normValue_mul (C_ne_zero.mpr cn) pn,normValue_C cn,one_mul]
  exact V

theorem chart_norm_square (A : Chart) :
    IsSquare (chartKummerValue (0:ℚ) A *
      Algebra.norm ℚ (chartKummerValue thetaA A) *
      Algebra.norm ℚ (chartKummerValue thetaB A)) := by
  let u := scaledPolynomial A.u
  let w := scaledPolynomial A.v
  let v := C ((4620:ℚ)^2)*w
  have D : u ∣ F-v^2 := by
    obtain ⟨r,hr⟩ := A.valid
    change curvePolynomial ℚ-A.v^2=A.u*r at hr
    have H := congrArg scaledPolynomial hr
    simp only [map_sub,map_pow,map_mul] at H
    have E : F-v^2=C ((4620:ℚ)^4)*(scaledPolynomial (curvePolynomial ℚ)-w^2) := by
      change monicModel ℚ-v^2=_
      rw [scaled_curve]
      simp only [v,mul_pow,←C_pow,←pow_mul,mul_sub]
    rw [E,show scaledPolynomial (curvePolynomial ℚ)-w^2=u*scaledPolynomial r from H]
    exact ⟨C ((4620:ℚ)^4)*scaledPolynomial r, by ring⟩
  have un : u≠0 := by
    intro E
    apply A.monic.ne_zero
    apply scaledPolynomial.injective
    rwa [map_zero]
  change IsSquare (
    kummerBranchValue ((monicModel ℚ).map (algebraMap ℚ ℚ)) 0 (u.map (algebraMap ℚ ℚ)) *
    Algebra.norm ℚ (kummerBranchValue
      ((monicModel ℚ).map (algebraMap ℚ (QuadraticField 105))) thetaA
      (u.map (algebraMap ℚ (QuadraticField 105)))) *
    Algebra.norm ℚ (kummerBranchValue
      ((monicModel ℚ).map (algebraMap ℚ (QuadraticField 385))) thetaB
      (u.map (algebraMap ℚ (QuadraticField 385)))))
  rw [model_map,model_map,model_map]
  change IsSquare (normValue u)
  exact polynomial_norm_square un D

/-- Field norm on actual square classes, induced by norm on field units. -/
def squareClassNorm (K : Type*) [Field K] [Algebra ℚ K] : SquareClasses K →* SquareClasses ℚ :=
  QuotientGroup.map _ _ (Units.map (Algebra.norm ℚ (S:=K))) (by
    rintro u ⟨s,rfl⟩
    refine ⟨Units.map (Algebra.norm ℚ (S:=K)) s,?_⟩
    change _ ^ 2 = Units.map (Algebra.norm ℚ (S:=K)) (s^2)
    rw [map_pow])

theorem norm_nonzero {K : Type*} [Field K] [Algebra ℚ K] {x : K} (xn : x≠0) :
    Algebra.norm ℚ x≠0 := (Units.map (Algebra.norm ℚ (S:=K)) (Units.mk0 x xn)).ne_zero

theorem squareClassNorm_apply {K : Type*} [Field K] [Algebra ℚ K] (x : K) (xn : x≠0) :
    squareClassNorm K (squareClass x xn)=squareClass (Algebra.norm ℚ x) (norm_nonzero xn) := by
  unfold squareClass squareClassNorm
  change QuotientGroup.mk' _ (Units.map (Algebra.norm ℚ (S:=K)) (Units.mk0 x xn))=
    QuotientGroup.mk' _ (Units.mk0 (Algebra.norm ℚ x) (norm_nonzero xn))
  apply congrArg (QuotientGroup.mk' _)
  apply Units.ext
  rfl

private theorem squareClass_mul {x y : ℚ} (xn : x≠0) (yn : y≠0) :
    squareClass x xn*squareClass y yn=squareClass (x*y) (mul_ne_zero xn yn) := by
  unfold squareClass
  rw [←map_mul]
  apply congrArg (QuotientGroup.mk' _)
  apply Units.ext
  rfl

theorem squareClass_of_square {x : ℚ} (xn : x≠0) (h : IsSquare x) : squareClass x xn=1 := by
  obtain ⟨s,hs⟩ := h.exists_sq
  have sn : s≠0 := by
    intro z
    apply xn
    simp [hs,z]
  rw [class_remove_square (a:=1) one_ne_zero sn xn (by simpa using hs)]
  change QuotientGroup.mk' _ (Units.mk0 (1:ℚ) one_ne_zero)=1
  have E : Units.mk0 (1:ℚ) one_ne_zero=1 := by apply Units.ext; rfl
  rw [E,map_one]

/-- The actual map on the exact affine class group satisfies the norm
condition, without any restriction on the chart degree or branch support. -/
theorem etaleEvaluation_norm (G : DivisorClass) :
    Additive.toMul (etaleEvaluation G).1 *
      squareClassNorm (QuadraticField 105) (Additive.toMul (etaleEvaluation G).2.1) *
      squareClassNorm (QuadraticField 385) (Additive.toMul (etaleEvaluation G).2.2)=1 := by
  obtain ⟨A,hA⟩ := exists_chart G
  obtain ⟨r₀,rA,rB⟩ := branch_roots
  rw [←hA]
  change Additive.toMul (branchKummer 0 r₀ (chartClass A)) *
    squareClassNorm _ (Additive.toMul (branchKummer thetaA rA (chartClass A))) *
    squareClassNorm _ (Additive.toMul (branchKummer thetaB rB (chartClass A)))=1
  rw [branchKummer_on_chart,branchKummer_on_chart,branchKummer_on_chart]
  change squareClass _ _ * squareClassNorm _ (squareClass _ _) *
    squareClassNorm _ (squareClass _ _)=1
  rw [squareClassNorm_apply,squareClassNorm_apply,squareClass_mul,squareClass_mul]
  exact squareClass_of_square _ (chart_norm_square A)

/-- Any representatives of the three actual classes satisfy the same norm
condition, since the field norm is defined on square classes. -/
theorem representative_norm_square (G : DivisorClass)
    {q : ℚ} {u : QuadraticField 105} {w : QuadraticField 385}
    (qn : q≠0) (un : u≠0) (wn : w≠0)
    (hq : Additive.ofMul (squareClass q qn)=(etaleEvaluation G).1)
    (hu : Additive.ofMul (squareClass u un)=(etaleEvaluation G).2.1)
    (hw : Additive.ofMul (squareClass w wn)=(etaleEvaluation G).2.2) :
    IsSquare (q*Algebra.norm ℚ u*Algebra.norm ℚ w) := by
  have H := etaleEvaluation_norm G
  rw [←hq,←hu,←hw] at H
  change squareClass q qn * squareClassNorm _ (squareClass u un) *
    squareClassNorm _ (squareClass w wn)=1 at H
  rw [squareClassNorm_apply,squareClassNorm_apply,squareClass_mul,squareClass_mul] at H
  exact squareClass_square _ H

#print axioms representative_norm_square
#print axioms polynomial_norm_square
#print axioms chart_norm_square
#print axioms squareClassNorm_apply
#print axioms etaleEvaluation_norm
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImageNorm

