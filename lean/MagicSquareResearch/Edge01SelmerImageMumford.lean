import MagicSquareResearch.Edge01SelmerImageGood

/-! Even valuations at all good prime ideals for the regularized values of
arbitrary charts on the monic model. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImage

open Polynomial IsDedekindDomain NumberField UniqueFactorizationMonoid
open Edge01Abel Edge01Abel.Cantor Edge01SelmerRank Edge01SquareDisk
open scoped NumberField
noncomputable section

variable {K : Type*} [Field K] [NumberField K]

/-- Exclude primes above the rational primes dividing 2AB(A-B). -/
def GoodPlace (v : HeightOneSpectrum (𝓞 K)) : Prop :=
  (2:𝓞 K) ∉ v.asIdeal ∧ (3:𝓞 K) ∉ v.asIdeal ∧ (5:𝓞 K) ∉ v.asIdeal ∧
  (7:𝓞 K) ∉ v.asIdeal ∧ (11:𝓞 K) ∉ v.asIdeal ∧ (17:𝓞 K) ∉ v.asIdeal

omit [NumberField K] in
private theorem lift_good {L : Type*} [Field L] [NumberField L] [Algebra K L]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 L))
    (hov : w.asIdeal.LiesOver v.asIdeal) (good : GoodPlace v) :
    GoodValues (w.valuation L) := by
  let _ : w.asIdeal.LiesOver v.asIdeal := hov
  have unit (c : 𝓞 K) (H : c ∉ v.asIdeal) :
      w.valuation L (algebraMap K L (c:K))=1 := by
    change w.valuation L ((algebraMap (𝓞 K) (𝓞 L) c : 𝓞 L):L)=1
    rw [w.valuation_of_algebraMap,w.intValuation_eq_one_iff]
    intro bad
    apply H
    rw [w.asIdeal.over_def v.asIdeal]
    exact bad
  obtain ⟨h2,h3,h5,h7,h11,h17⟩ := good
  exact ⟨by simpa only [map_ofNat] using unit 2 h2,
    by simpa only [map_ofNat] using unit 3 h3,
    by simpa only [map_ofNat] using unit 5 h5,
    by simpa only [map_ofNat] using unit 7 h7,
    by simpa only [map_ofNat] using unit 11 h11,
    by simpa only [map_ofNat] using unit 17 h17⟩

private theorem values_at_place (v : HeightOneSpectrum (𝓞 K)) (good : GoodPlace v) :
    GoodValues (v.valuation K) := by
  obtain ⟨h2,h3,h5,h7,h11,h17⟩ := good
  have unit (c : 𝓞 K) (h : c ∉ v.asIdeal) : v.valuation K (c:K)=1 := by
    rw [v.valuation_of_algebraMap,v.intValuation_eq_one_iff]
    exact h
  exact ⟨by simpa only [map_ofNat] using unit 2 h2,
    by simpa only [map_ofNat] using unit 3 h3,
    by simpa only [map_ofNat] using unit 5 h5,
    by simpa only [map_ofNat] using unit 7 h7,
    by simpa only [map_ofNat] using unit 11 h11,
    by simpa only [map_ofNat] using unit 17 h17⟩

/-- Translate a closed abscissa by the branch root. The norm of the
translated generator is its signed polynomial value at the branch root. -/
private theorem irreducible_eval (v : HeightOneSpectrum (𝓞 K)) (good : GoodPlace v)
    {θ : K} (root : (monicModel K).eval θ=0)
    {p q : K[X]} (irr : Irreducible p) (monic : p.Monic) (divides : p ∣ monicModel K-q^2) :
    IsSquare (v.valuation K (p.eval θ)) := by
  classical
  let tr := algEquivAevalXAddC θ
  let g := tr p
  have shift : g=p.comp (X+C θ) := rfl
  have gMonic : g.Monic := shift ▸ monic.comp_X_add_C θ
  have gIrr : Irreducible g := (MulEquiv.irreducible_iff (f:=tr.toMulEquiv)).mpr irr
  let _ : Fact (Irreducible g) := ⟨gIrr⟩
  let L := AdjoinRoot g
  let _ : Module.Finite K L := (AdjoinRoot.powerBasis gMonic.ne_zero).finite
  let _ : NumberField L := NumberField.of_module_finite K L
  let z : L := AdjoinRoot.root g
  let x : L := z+algebraMap K L θ
  have gx : aeval z g=0 :=
    (AdjoinRoot.aeval_eq (f:=g) g).trans AdjoinRoot.mk_self
  have G := (congrArg (fun r : K[X] => aeval z r) shift).symm.trans gx
  rw [Polynomial.aeval_comp] at G
  have px : aeval x p=0 := by simpa [x] using G
  obtain ⟨r,E⟩ := divides
  have Q : aeval x (monicModel K)-(aeval x q)^2=0 := by
    simpa only [map_sub,map_pow,map_mul,px,zero_mul] using congrArg (aeval x) E
  have eqn : (aeval x q)^2=f x := by
    have H := (sub_eq_zero.mp Q).symm
    have A : (462:L)^2*105=22411620 := by norm_num
    have B : (240:L)^2*385=22176000 := by norm_num
    simpa only [monicModel,f,a,b,map_mul,map_sub,map_pow,aeval_X,aeval_C,map_ofNat,A,B] using H
  have rt : f (algebraMap K L θ)=0 := by
    rw [eval_model] at root
    simpa only [f,a,b,map_mul,map_sub,map_pow,map_ofNat,map_zero]
      using congrArg (algebraMap K L) root
  have g0 : g.coeff 0=p.eval θ := by
    rw [coeff_zero_eq_eval_zero,shift,eval_comp]
    simp
  have mp : minpoly K (AdjoinRoot.root g)=g := by
    rw [AdjoinRoot.minpoly_root gMonic.ne_zero,gMonic.leadingCoeff,inv_one,C_1,mul_one]
  have norm_z : Algebra.norm K z=(-1:K)^g.natDegree*p.eval θ := by
    have H := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis gMonic.ne_zero)
    simpa only [AdjoinRoot.powerBasis_dim,AdjoinRoot.powerBasis_gen,mp,g0,z] using H
  have N := MagicSquareCenter.MixedKummerRelative.norm_parity v z (fun w hov => by
    have H := shift_square (w.valuation L) (lift_good v w hov good) eqn rt
    simpa only [x,add_sub_cancel_right] using H)
  simpa only [norm_z,map_mul,map_pow,Valuation.map_neg,map_one,one_pow,one_mul] using N

private theorem irreducible_value (v : HeightOneSpectrum (𝓞 K)) (good : GoodPlace v)
    {θ : K} (root : (monicModel K).eval θ=0)
    {p q : K[X]} (irr : Irreducible p) (monic : p.Monic) (divides : p ∣ monicModel K-q^2) :
    IsSquare (v.valuation K (kummerBranchValue (monicModel K) θ p)) := by
  by_cases zero : p.eval θ=0
  · have d : X-C θ ∣ p := dvd_iff_isRoot.mpr zero
    have E : p=X-C θ :=
      eq_of_monic_of_associated monic (monic_X_sub_C θ)
        ((irreducible_X_sub_C θ).associated_of_dvd irr d).symm
    rw [E]
    have T : taylor θ (X-C θ)=X := by simp
    have value : kummerBranchValue (monicModel K) θ (X-C θ)=
        ((monicModel K).derivative.eval θ)⁻¹ := by
      simp [kummerBranchValue,branchValue,signedHead,T,trailingCoeff]
    rw [value,Valuation.map_inv,derivative_unit _ (values_at_place v good) root,inv_one]
    exact ⟨1,by simp⟩
  · rw [kummerBranchValue_of_eval_ne_zero _ _ monic zero,map_mul,map_pow,
      Valuation.map_neg,map_one,one_pow,one_mul]
    exact irreducible_eval v good root irr monic divides

omit [NumberField K] in
private theorem value_C (θ c : K) (cn : c≠0) :
    kummerBranchValue (monicModel K) θ (C c)=1 := by
  simp [kummerBranchValue,branchValue,signedHead,natTrailingDegree_C,trailingCoeff,cn]

/-- The good-place restriction on the regularized evaluation of any
nonzero chart polynomial, of any degree or leading coefficient. -/
theorem polynomial_value (v : HeightOneSpectrum (𝓞 K)) (good : GoodPlace v)
    {θ : K} (root : (monicModel K).eval θ=0)
    {u q : K[X]} (un : u≠0) (divides : u ∣ monicModel K-q^2) :
    IsSquare (v.valuation K (kummerBranchValue (monicModel K) θ u)) := by
  classical
  let factors := normalizedFactors u
  have F : C u.leadingCoeff*factors.prod=u := leadingCoeff_mul_prod_normalizedFactors u
  let P := monicModel K
  let S (p : K[X]) := IsSquare (v.valuation K (kummerBranchValue P θ p))
  have fact (p : K[X]) (hp : p∈factors) : p≠0 ∧ S p := by
    obtain ⟨I,M,D⟩ := (Polynomial.mem_normalizedFactors_iff un).mp hp
    exact ⟨I.ne_zero,irreducible_value v good root I M (D.trans divides)⟩
  have prod (s : Multiset K[X]) (H : ∀ p ∈ s, p≠0 ∧ S p) : s.prod≠0 ∧ S s.prod := by
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.prod_zero]
      refine ⟨one_ne_zero,?_⟩
      change IsSquare (v.valuation K (kummerBranchValue P θ 1))
      rw [←C_1,value_C θ 1 one_ne_zero,map_one]
      exact ⟨1,by simp⟩
    | cons p s ih =>
      obtain ⟨pn,Vp⟩ := H p (Multiset.mem_cons_self _ _)
      obtain ⟨sn,Vs⟩ := ih (fun r hr => H r (Multiset.mem_cons_of_mem hr))
      rw [Multiset.prod_cons]
      refine ⟨mul_ne_zero pn sn,?_⟩
      change IsSquare (v.valuation K (kummerBranchValue P θ (p*s.prod)))
      rw [kummerBranchValue_mul _ _ pn sn,map_mul]
      exact Vp.mul Vs
  obtain ⟨fn,Vf⟩ := prod factors fact
  have cn := leadingCoeff_ne_zero.mpr un
  rw [←F,kummerBranchValue_mul _ _ (C_ne_zero.mpr cn) fn,value_C θ _ cn,one_mul]
  exact Vf

theorem mapped_model : (monicModel ℚ).map (algebraMap ℚ K)=monicModel K := by
  simp [monicModel,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_pow]

/-- Good-place parity on the exact signed chart value used by branchKummer. -/
theorem chart_value (v : HeightOneSpectrum (𝓞 K)) (good : GoodPlace v)
    {θ : K} (root : ((monicModel ℚ).map (algebraMap ℚ K)).eval θ=0) (A : Chart) :
    IsSquare (v.valuation K (chartKummerValue θ A)) := by
  let u := scaledPolynomial A.u
  let w := scaledPolynomial A.v
  let q := C ((4620:ℚ)^2)*w
  have D : u ∣ monicModel ℚ-q^2 := by
    obtain ⟨r,hr⟩ := A.valid
    change curvePolynomial ℚ-A.v^2=A.u*r at hr
    have H := congrArg scaledPolynomial hr
    simp only [map_sub,map_pow,map_mul] at H
    have E : monicModel ℚ-q^2=C ((4620:ℚ)^4)*(scaledPolynomial (curvePolynomial ℚ)-w^2) := by
      rw [scaled_curve]
      simp only [q,mul_pow,←C_pow,←pow_mul,mul_sub]
    rw [E,show scaledPolynomial (curvePolynomial ℚ)-w^2=u*scaledPolynomial r from H]
    exact ⟨C ((4620:ℚ)^4)*scaledPolynomial r, by ring⟩
  have un : u.map (algebraMap ℚ K)≠0 := by
    intro E
    apply A.monic.ne_zero
    apply scaledPolynomial.injective
    rw [map_zero]
    exact (Polynomial.map_eq_zero_iff (algebraMap ℚ K).injective).mp E
  have B : u.map (algebraMap ℚ K) ∣ monicModel K-(q.map (algebraMap ℚ K))^2 := by
    obtain ⟨r,hr⟩ := D
    refine ⟨r.map (algebraMap ℚ K),?_⟩
    simpa only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,mapped_model] using
      congrArg (Polynomial.map (algebraMap ℚ K)) hr
  change IsSquare (v.valuation K
    (kummerBranchValue ((monicModel ℚ).map (algebraMap ℚ K)) θ (u.map (algebraMap ℚ K))))
  rw [mapped_model] at root ⊢
  exact polynomial_value v good root un B

#print axioms polynomial_value
#print axioms chart_value
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImage

