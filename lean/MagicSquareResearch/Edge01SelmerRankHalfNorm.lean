import MagicSquareResearch.Edge01SelmerRankHalfRoots

/-! The unscaled conic norm from the three branch square roots of Edge01. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel Edge01Abel.Cantor Polynomial
noncomputable section

private def conicU (l D : ℚ) : ℚ[X] := (X+C l)^2-C D

private def tau {K : Type*} [Field K] [Algebra ℚ K] (l : ℚ) (θ s : K) : K :=
  θ+algebraMap ℚ K l+s

private theorem tau_relation {K : Type*} [Field K] [Algebra ℚ K]
    {l D : ℚ} {θ s : K} (h : s^2=(θ+algebraMap ℚ K l)^2-algebraMap ℚ K D) :
    (tau l θ s)^2=algebraMap ℚ K 2*(θ+algebraMap ℚ K l)*tau l θ s-algebraMap ℚ K D := by
  unfold tau
  rw [map_ofNat]
  linear_combination h

private theorem tau_ne_zero {K : Type*} [Field K] [Algebra ℚ K]
    {l D : ℚ} {θ s : K} (dn : D≠0)
    (h : s^2=(θ+algebraMap ℚ K l)^2-algebraMap ℚ K D) : tau l θ s≠0 := by
  intro z
  have E := tau_relation h
  rw [z,mul_zero,zero_pow (by decide : 2≠0),zero_sub] at E
  exact dn ((algebraMap ℚ K).injective (by simpa only [map_zero,neg_eq_zero] using E.symm))

private theorem scalar_sub_mul {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (M : Matrix I I R) (p q : R) :
    (Matrix.scalar I p-M)*(Matrix.scalar I q-M)=
      Matrix.scalar I (p*q)-Matrix.scalar I (p+q)*M+M^2 := by
  rw [sub_mul,mul_sub,mul_sub,←map_mul,map_add,add_mul,pow_two]
  rw [←Matrix.scalar_comm q (fun a => Commute.all q a) M]
  abel

private def cp {K : Type*} [Field K] [Algebra ℚ K] (B : PowerBasis ℚ K) (z : K) : ℚ[X] :=
  (Algebra.leftMulMatrix B.basis z).charpoly

private theorem cp_eval₂ {K R : Type*} [Field K] [Algebra ℚ K] [CommRing R]
    (B : PowerBasis ℚ K) (f : ℚ →+* R) (z : K) (t : R) :
    (cp B z).eval₂ f t=
      (Matrix.scalar (Fin B.dim) t-f.mapMatrix (Algebra.leftMulMatrix B.basis z)).det := by
  rw [cp,←Polynomial.eval_map,←Matrix.charpoly_map,Matrix.eval_charpoly]
  rfl

/-- Pair the two conjugate factors using the determinant of their
multiplication matrix over the given coefficient ring. -/
private theorem quadratic_pair {K R : Type*} [Field K] [Algebra ℚ K] [CommRing R]
    (B : PowerBasis ℚ K) (dim : B.dim=2) (f : ℚ →+* R)
    {l D : ℚ} {θ s : K} {g : ℚ[X]} (θp : cp B θ=g)
    (hs : s^2=(θ+algebraMap ℚ K l)^2-algebraMap ℚ K D)
    {x p q : R} (pq : p*q=f D) (sum : p+q=f 2*(x+f l)) :
    (cp B (tau l θ s)).eval₂ f p * (cp B (tau l θ s)).eval₂ f q =
      f ((-2)^2*Algebra.norm ℚ (tau l θ s))*g.eval₂ f x := by
  let μ : K →+* Matrix (Fin B.dim) (Fin B.dim) R :=
    f.mapMatrix.comp (Algebra.leftMulMatrix B.basis).toRingHom
  let J := Matrix.scalar (α:=R) (Fin B.dim)
  let t := tau l θ s
  have base (v : ℚ) : μ (algebraMap ℚ K v)=J (f v) := by
    change f.mapMatrix (Algebra.leftMulMatrix B.basis (algebraMap ℚ K v))=_
    rw [AlgHom.commutes]
    ext i j
    by_cases h : i=j <;> simp [J,Matrix.algebraMap_matrix_apply,Matrix.diagonal,h]
  have N : (μ t)^2=J (f 2)*(μ θ+J (f l))*μ t-J (f D) := by
    simpa only [map_pow,map_sub,map_mul,map_add,base,t] using congrArg μ (tau_relation hs)
  have pair : (J p-μ t)*(J q-μ t)=J (f (-2))*(J x-μ θ)*μ t := by
    rw [scalar_sub_mul,pq,sum,map_mul,map_add,N,map_neg f,map_neg J]
    dsimp only [J]
    noncomm_ring
  have θD : (J x-μ θ).det=g.eval₂ f x :=
    (cp_eval₂ B f θ x).symm.trans (congrArg (fun P : ℚ[X] => P.eval₂ f x) θp)
  have tN : (μ t).det=f (Algebra.norm ℚ t) := by
    change (f.mapMatrix (Algebra.leftMulMatrix B.basis t)).det=_
    rw [←RingHom.map_det,Algebra.norm_eq_matrix_det B.basis]
  have d2 : (J (f (-2))).det=f ((-2:ℚ)^2) := by
    rw [map_pow]
    simp [J,Matrix.det_diagonal,dim]
  rw [cp_eval₂,cp_eval₂,←Matrix.det_mul]
  change ((J p-μ t)*(J q-μ t)).det=_
  rw [pair,Matrix.det_mul,Matrix.det_mul,d2,θD,tN,map_mul]
  ring

def normThetaA : QuadraticField 105 := algebraMap ℚ _ 462*quadraticGenerator 105
def normThetaB : QuadraticField 385 := algebraMap ℚ _ 240*quadraticGenerator 385

private theorem nsqA : ¬IsSquare (105:ℚ) := by decide +kernel
private theorem nsqB : ¬IsSquare (385:ℚ) := by decide +kernel

/-- Each quadratic factor of this polynomial is the norm of the
corresponding linear factor over the quadratic field. -/
def quadraticNormPolynomial (l s₀ : ℚ) (sA : QuadraticField 105) (sB : QuadraticField 385) : ℚ[X] :=
  (X-C (l+s₀))*cp (quadraticPowerBasis 105) (tau l normThetaA sA)*
    cp (quadraticPowerBasis 385) (tau l normThetaB sB)

private def normConstant (l s₀ : ℚ) (sA : QuadraticField 105) (sB : QuadraticField 385) : ℚ :=
  (-2)^5*(l+s₀)*Algebra.norm ℚ (tau l normThetaA sA)*Algebra.norm ℚ (tau l normThetaB sB)

private theorem normConstant_ne_zero {l D s₀ : ℚ} {sA : QuadraticField 105} {sB : QuadraticField 385}
    (dn : D≠0) (h₀ : s₀^2=l^2-D)
    (hA : sA^2=(normThetaA+algebraMap ℚ _ l)^2-algebraMap ℚ _ D)
    (hB : sB^2=(normThetaB+algebraMap ℚ _ l)^2-algebraMap ℚ _ D) : normConstant l s₀ sA sB≠0 := by
  have : FiniteDimensional ℚ (QuadraticField 105) := (quadraticPowerBasis 105).finite
  have : FiniteDimensional ℚ (QuadraticField 385) := (quadraticPowerBasis 385).finite
  have h : (l+s₀)*(l-s₀)=D := by linear_combination -h₀
  have z : l+s₀≠0 := by intro E; rw [E,zero_mul] at h; exact dn h.symm
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) z)
    (Algebra.norm_ne_zero_iff.mpr (tau_ne_zero dn hA))) (Algebra.norm_ne_zero_iff.mpr (tau_ne_zero dn hB))

private theorem paired {R : Type*} [CommRing R] (f : ℚ →+* R)
    {l D s₀ : ℚ} {sA : QuadraticField 105} {sB : QuadraticField 385}
    (h₀ : s₀^2=l^2-D)
    (hA : sA^2=(normThetaA+algebraMap ℚ _ l)^2-algebraMap ℚ _ D)
    (hB : sB^2=(normThetaB+algebraMap ℚ _ l)^2-algebraMap ℚ _ D)
    {x p q : R} (pq : p*q=f D) (sum : p+q=f 2*(x+f l)) :
    (quadraticNormPolynomial l s₀ sA sB).eval₂ f p*(quadraticNormPolynomial l s₀ sA sB).eval₂ f q=
      f (normConstant l s₀ sA sB)*(monicModel ℚ).eval₂ f x := by
  have PA : cp (quadraticPowerBasis 105) normThetaA=X^2-C ((462:ℚ)^2*105) := by
    simpa [cp,normThetaA] using quadratic_branch_charpoly 105 nsqA 462 (by norm_num)
  have PB : cp (quadraticPowerBasis 385) normThetaB=X^2-C ((240:ℚ)^2*385) := by
    simpa [cp,normThetaB] using quadratic_branch_charpoly 385 nsqB 240 (by norm_num)
  have HA := quadratic_pair _ (quadraticPowerBasis_dim 105 nsqA) f PA hA pq sum
  have HB := quadratic_pair _ (quadraticPowerBasis_dim 385 nsqB) f PB hB pq sum
  have e : (l+s₀)^2=2*l*(l+s₀)-D := by linear_combination h₀
  have eF := congrArg f e
  simp only [map_pow,map_sub,map_mul] at eF
  have H0 : (p-f (l+s₀))*(q-f (l+s₀))=f (-2*(l+s₀))*x := by
    rw [map_mul,map_neg]
    linear_combination pq-f (l+s₀)*sum+eF
  let a := cp (quadraticPowerBasis 105) (tau l normThetaA sA)
  let b := cp (quadraticPowerBasis 385) (tau l normThetaB sB)
  simp only [quadraticNormPolynomial,eval₂_mul,eval₂_sub,eval₂_X,eval₂_C]
  change (p-f (l+s₀))*a.eval₂ f p*b.eval₂ f p*((q-f (l+s₀))*a.eval₂ f q*b.eval₂ f q)=_
  rw [show (p-f (l+s₀))*a.eval₂ f p*b.eval₂ f p*((q-f (l+s₀))*a.eval₂ f q*b.eval₂ f q)=
    ((p-f (l+s₀))*(q-f (l+s₀)))*(a.eval₂ f p*a.eval₂ f q)*(b.eval₂ f p*b.eval₂ f q) by ring]
  change a.eval₂ f p*a.eval₂ f q=_ at HA
  change b.eval₂ f p*b.eval₂ f q=_ at HB
  rw [H0,HA,HB]
  simp only [normConstant,monicModel,eval₂_mul,eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,
    map_mul,map_pow,map_neg]
  ring

private abbrev Conic (l D : ℚ) := QuadraticAlgebra ℚ[X] (conicU l D) 0

/-- The selected three roots give a polynomial norm on the monic model.
A root of the abscissa at a branch point is allowed to be zero. -/
theorem raw_quadratic_norm {l D s₀ : ℚ} {sA : QuadraticField 105} {sB : QuadraticField 385}
    (dn : D≠0) (h₀ : s₀^2=l^2-D)
    (hA : sA^2=(normThetaA+algebraMap ℚ _ l)^2-algebraMap ℚ _ D)
    (hB : sB^2=(normThetaB+algebraMap ℚ _ l)^2-algebraMap ℚ _ D) :
    ∃ W S : ℚ[X], ∃ n : ℚ, n≠0 ∧ W^2-((X+C l)^2-C D)*S^2=C n*monicModel ℚ := by
  let j := algebraMap ℚ[X] (Conic l D)
  let i := j.comp C
  let p : Conic l D := ⟨X+C l,1⟩
  let q : Conic l D := ⟨X+C l,-1⟩
  let M := quadraticNormPolynomial l s₀ sA sB
  let U := M.eval₂ i p
  let n := normConstant l s₀ sA sB
  have pq : p*q=i D := by
    apply QuadraticAlgebra.ext
    · change (X+C l)*(X+C l)+conicU l D*1*(-1)=C D
      unfold conicU
      ring
    · change (X+C l)*(-1)+1*(X+C l)+(0:ℚ[X])*1*(-1)=0
      ring
  have sum : p+q=i 2*(j X+i l) := by
    change p+q=j (C 2)*(j X+j (C l))
    rw [←map_add,←map_mul]
    apply QuadraticAlgebra.ext
    · change (X+C l)+(X+C l)=C 2*(X+C l)
      rw [show C (2:ℚ)=C (1:ℚ)+C 1 by rw [←map_add]; norm_num,map_one]
      ring
    · change (1:ℚ[X])+(-1)=0
      simp
  have st : star U=M.eval₂ i q := by
    change (starRingEnd (Conic l D)) (M.eval₂ i p)=_
    rw [Polynomial.hom_eval₂]
    have I : (starRingEnd (Conic l D)).comp i=i := by
      apply RingHom.ext
      intro k
      change star (j (C k))=j (C k)
      apply QuadraticAlgebra.ext <;> simp [j,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star]
    have P : (starRingEnd (Conic l D)) p=q := by
      rw [starRingEnd_apply]
      apply QuadraticAlgebra.ext
      · change (X+C l)+(0:ℚ[X])*1=X+C l
        simp
      · rfl
    rw [I,P]
  have eval_base : (monicModel ℚ).eval₂ i (j X)=j (monicModel ℚ) := by
    rw [←Polynomial.hom_eval₂,eval₂_C_X]
  have N : QuadraticAlgebra.norm U=C n*monicModel ℚ := by
    apply QuadraticAlgebra.algebraMap_injective (R:=ℚ[X]) (a:=conicU l D) (b:=0)
    rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,st]
    have H := paired i h₀ hA hB pq sum
    change U*M.eval₂ i q=i n*(monicModel ℚ).eval₂ i (j X) at H
    rw [eval_base] at H
    exact H.trans (map_mul j _ _).symm
  refine ⟨U.re,U.im,n,normConstant_ne_zero dn h₀ hA hB,?_⟩
  have E : QuadraticAlgebra.norm U=U.re^2-conicU l D*U.im^2 := by
    change U.re*U.re+0*U.re*U.im-conicU l D*U.im*U.im=_
    ring
  rwa [E] at N

#print axioms raw_quadratic_norm

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
