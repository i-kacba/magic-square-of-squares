import MagicSquareResearch.MixedKummerRelative
import MagicSquareResearch.MixedKummerReal

/-! The norm bridge applied directly to a rational Mumford polynomial. -/
namespace MagicSquareCenter.MixedKummerRelative

open Polynomial IsDedekindDomain NumberField UniqueFactorizationMonoid
open MixedDescentValuations (quintic branchEvaluation)
open MixedQuarticOrder (K theta)
open MixedKummerReal (curve mumfordValue mumfordValue_eq_aeval)
open scoped NumberField Classical
noncomputable section

/-- Each irreducible factor is treated as a closed point, even when it
does not split over the quartic field. Translate the generator by theta so
that its norm is the signed constant term of its minimal polynomial. -/
private theorem irreducible_factor_value (v : HeightOneSpectrum (𝓞 K)) (good : GoodPlace v)
    {f b : K[X]} (irr : Irreducible f) (monic : f.Monic) (divides : f ∣ curve K-b^2) :
    IsSquare (v.valuation K (f.eval theta)) := by
  classical
  by_cases zero : f.eval theta=0
  · simp [zero]
  let tr := algEquivAevalXAddC theta
  let g := tr f
  have shift : g=f.comp (X+C theta) := rfl
  have gMonic : g.Monic := shift ▸ monic.comp_X_add_C theta
  have gIrr : Irreducible g := (MulEquiv.irreducible_iff (f:=tr.toMulEquiv)).mpr irr
  let _ : Fact (Irreducible g) := ⟨gIrr⟩
  let L := AdjoinRoot g
  let _ : Module.Finite K L := (AdjoinRoot.powerBasis gMonic.ne_zero).finite
  let _ : NumberField L := NumberField.of_module_finite K L
  let z : L := AdjoinRoot.root g
  let x : L := z+algebraMap K L theta
  have gx : aeval z g=0 := by
    exact (AdjoinRoot.aeval_eq (f:=g) g).trans AdjoinRoot.mk_self
  have G := (congrArg (fun p : K[X] => aeval z p) shift).symm.trans gx
  rw [Polynomial.aeval_comp] at G
  have fx : aeval x f=0 := by simpa [x] using G
  obtain ⟨a,E⟩ := divides
  have Q : aeval x (curve K)-(aeval x b)^2=0 := by
    simpa only [map_sub,map_pow,map_mul,fx,zero_mul] using congrArg (aeval x) E
  have eqn : (aeval x b)^2=quintic x := by
    have H := (sub_eq_zero.mp Q).symm
    simpa [curve,MixedQuarticOrder.poly,quintic,map_ofNat] using H
  have g0 : g.coeff 0=f.eval theta := by
    rw [coeff_zero_eq_eval_zero,shift,eval_comp]
    simp
  have mp : minpoly K (AdjoinRoot.root g)=g := by
    rw [AdjoinRoot.minpoly_root gMonic.ne_zero,gMonic.leadingCoeff,inv_one,C_1,mul_one]
  have nz : Algebra.norm K z=(-1:K)^g.natDegree*f.eval theta := by
    have H := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis gMonic.ne_zero)
    simpa only [AdjoinRoot.powerBasis_dim,AdjoinRoot.powerBasis_gen,mp,g0,z] using H
  have z0 : z≠0 := by
    intro E
    rw [E,Algebra.norm_zero] at nz
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) zero) nz.symm
  have R : branchEvaluation x (algebraMap K L theta)=z := by
    have X : x≠algebraMap K L theta := by simpa [x] using z0
    rw [branchEvaluation,if_neg X]
    simp [x]
  have H := closed_point_beta (L:=L) v good eqn
  simpa only [R,nz,map_mul,map_pow,Valuation.map_neg,map_one,one_pow,one_mul] using H

theorem polynomial_value (v : HeightOneSpectrum (𝓞 K)) (good : GoodPlace v)
    {u b : K[X]} (monic : u.Monic) (divides : u ∣ curve K-b^2) :
    IsSquare (v.valuation K (u.eval theta)) := by
  classical
  let factors := normalizedFactors u
  have F : factors.prod=u := by
    simpa [factors,monic.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors u
  have factor (f : K[X]) (hf : f∈factors) : IsSquare (v.valuation K (f.eval theta)) := by
    obtain ⟨I,M,D⟩ := (Polynomial.mem_normalizedFactors_iff monic.ne_zero).mp hf
    exact irreducible_factor_value v good I M (D.trans divides)
  have product (s : Multiset K[X])
      (H : ∀ f ∈ s, IsSquare (v.valuation K (f.eval theta))) :
      IsSquare (v.valuation K (s.prod.eval theta)) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons f s ih =>
      rw [Multiset.prod_cons,eval_mul,map_mul]
      exact (H f (Multiset.mem_cons_self _ _)).mul
        (ih fun q hq => H q (Multiset.mem_cons_of_mem hq))
  rw [←F]
  exact product factors factor

/-- The actual signed Mumford evaluation has even valuations at the good
places. This applies without a bound on the degree. -/
theorem mumford_beta (v : HeightOneSpectrum (𝓞 K)) (good : GoodPlace v)
    {u b : ℚ[X]} (monic : u.Monic) (divides : u ∣ curve ℚ-b^2) :
    IsSquare (v.valuation K (mumfordValue u)) := by
  let a := algebraMap ℚ K
  have C : (curve ℚ).map a=curve K := by simp [curve,MixedQuarticOrder.poly,map_ofNat]
  have D : u.map a ∣ curve K-(b.map a)^2 := by
    obtain ⟨q,hq⟩ := divides
    refine ⟨q.map a,?_⟩
    simpa only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,C] using
      congrArg (Polynomial.map a) hq
  have H := polynomial_value v good (monic.map a) D
  simpa only [mumfordValue_eq_aeval,eval_map,aeval_def,map_mul,map_pow,Valuation.map_neg,
    map_one,one_pow,one_mul] using H

/-- Changing the representative of the second squareclass keeps its
valuation parity at every good place. -/
theorem mumford_beta_squareclass (v : HeightOneSpectrum (𝓞 K)) (good : GoodPlace v)
    {u b : ℚ[X]} (monic : u.Monic) (divides : u ∣ curve ℚ-b^2) {z q : K}
    (repr : z=mumfordValue u*q^2) : IsSquare (v.valuation K z) := by
  rw [repr,map_mul,map_pow]
  exact (mumford_beta v good monic divides).mul ((isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩)

/-- Convert the local square test into the exponent used in the integral
ideal factorization, after clearing denominators by a square. -/
theorem principal_factor_even (v : HeightOneSpectrum (𝓞 K)) {z : 𝓞 K} (zn : z≠0)
    (H : IsSquare (v.valuation K (z:K))) :
    Even ((normalizedFactors (Ideal.span {z})).count v.asIdeal) := by
  have I0 : (Ideal.span {z} : Ideal (𝓞 K))≠⊥ := by simpa using zn
  rw [HeightOneSpectrum.count_normalizedFactors_eq_multiplicity I0 v]
  obtain ⟨q,hq⟩ := H.exists_sq
  rw [v.valuation_of_algebraMap,v.intValuation_eq_exp_neg_multiplicity zn] at hq
  have E := congrArg WithZero.log hq
  rw [WithZero.log_exp,WithZero.log_pow] at E
  let k := multiplicity v.asIdeal (Ideal.span {z})
  change -(k:ℤ)=2 • WithZero.log q at E
  change Even k
  refine ⟨k/2,?_⟩
  simp only [two_nsmul] at E
  omega

#print axioms principal_factor_even
#print axioms mumford_beta_squareclass
#print axioms polynomial_value
#print axioms mumford_beta
end
end MagicSquareCenter.MixedKummerRelative
