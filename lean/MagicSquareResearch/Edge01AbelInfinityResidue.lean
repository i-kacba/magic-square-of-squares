import MagicSquareResearch.Edge01AbelPrincipalNorm
import MagicSquareResearch.Edge01AbelResidue
import MagicSquareResearch.MixedAbelInactiveCentersInfinity

/-! The global finite logarithm for the exact 43-adic relation is regular at infinity. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open Polynomial Cantor
open MagicSquareCenter.MixedAbelGlobalResidue
open MagicSquareCenter.MixedAbelInactiveCenters (ps_mul ps_inverse ps_ne_of_constant linear_at_infinity)
open MagicSquareCenter.MixedAbelBoundary (logPartial)
open scoped LaurentSeries PowerSeries Classical BigOperators
noncomputable section

variable {K : Type*} [Field K] [CharZero K]
local notation "L" => K⸨X⸩
local notation "S" => PowerSeries K

abbrev ScaledPair (K : Type*) [Field K] :=
  QuadraticAlgebra (RatFunc K) (pRat (monicModel K)) 0

def scaledPolynomial (K : Type*) [Field K] [CharZero K] (p : ℚ[X]) : K[X] :=
  (p.map (Rat.castHom K)).comp (C (4620:K)⁻¹*X)

private theorem scaled_degree (p : ℚ[X]) : (scaledPolynomial K p).natDegree=p.natDegree := by
  rw [scaledPolynomial,natDegree_comp,natDegree_map,natDegree_C_mul_X _ (by norm_num),mul_one]

private theorem scaled_ne_zero {p : ℚ[X]} (pn : p≠0) : scaledPolynomial K p≠0 := by
  intro Z
  have E := congrArg (fun q : K[X] => q.comp (C (4620:K)*X)) Z
  rw [scaledPolynomial,zero_comp,comp_assoc,mul_comp,C_comp,X_comp,←mul_assoc,
    ←map_mul,inv_mul_cancel₀ (by norm_num : (4620:K)≠0),map_one,one_mul,comp_X] at E
  exact (Polynomial.map_ne_zero pn) E

def scaledPrincipalPair (K : Type*) [Field K] [CharZero K] (z : Affine) (p : ℚ[X]) : ScaledPair K :=
  ⟨pRat (scaledPolynomial K z.re)/pRat (scaledPolynomial K p),
    pRat (scaledPolynomial K (C ((4620:ℚ)^2)⁻¹*z.im))/pRat (scaledPolynomial K p)⟩

private def constantPair : K →+* ScaledPair K :=
  (algebraMap (RatFunc K) (ScaledPair K)).comp ((algebraMap K[X] (RatFunc K)).comp C)

/-- Rational coefficient pair of the same normalized finite logarithm in
the scaled model, with coordinates Z=4620X and W=4620²Y. -/
def scaledLog (z : Affine) (p : ℚ[X]) (c : Kˣ) (j : ℕ) : ScaledPair K :=
  (logPartial j).eval₂ (constantPair.comp (Rat.castHom K))
    (scaledPrincipalPair K z p*constantPair ((c:K)⁻¹)-1)

omit [CharZero K] in
private theorem ps_polynomial (p : K[X]) : ps (p:S)=aeval (T:L) p := by
  let i : K[X] →ₐ[K] S := Polynomial.coeToPowerSeries.algHom K
  have I (q : K[X]) : i q=(q:S) := by
    change PowerSeries.map (algebraMap K K) (q:S)=_
    simp only [Algebra.algebraMap_self,PowerSeries.map_id,id_eq]
  have E : psAlg.comp i=aeval (T:L) := by
    apply Polynomial.algHom_ext
    rw [aeval_X]
    change ps (i X)=T
    rw [I,Polynomial.coe_X]
    exact HahnSeries.ofPowerSeries_X
  exact (congrArg (HahnSeries.ofPowerSeries ℤ K) (I p)).symm.trans (DFunLike.congr_fun E p)

private theorem T_nonzero : (T:L)≠0 := by simp

/-- Polynomial reflection is valid at infinity with a prescribed width. -/
private theorem reflect_at_infinity (p : K[X]) (n : ℕ) (h : p.natDegree≤n) :
    ps (p.reflect n:S)=infinity (pRat p)*(T:L)^n := by
  let : Invertible ((T:L)⁻¹) := invertibleOfNonzero (inv_ne_zero T_nonzero)
  have E := eval₂_reflect_mul_pow (algebraMap K L) (T:L)⁻¹ n p h
  rw [invOf_eq_inv,inv_inv,inv_pow,←aeval_def,←aeval_def,←div_eq_mul_inv] at E
  rw [ps_polynomial,infinity_poly]
  exact (div_eq_iff (pow_ne_zero _ T_nonzero)).mp E

/-- A degree gap of k gives a factor `T^k` in the regular expansion at infinity. -/
private theorem fraction_at_infinity (p q : K[X]) (qn : q≠0) (k : ℕ)
    (bound : p≠0 → p.natDegree+k≤q.natDegree) :
    ∃ B : S, infinity (pRat p/pRat q)=(T:L)^k*ps B := by
  by_cases Z : p=0
  · exact ⟨0,by simp [Z]⟩
  let n := q.natDegree
  let m := n-k
  let P : S := (p.reflect m : K[X])
  let Q : S := (q.reflect n : K[X])
  have H := bound Z
  have hp : p.natDegree ≤ m := by dsimp [m,n]; omega
  have nk : m+k=n := by dsimp [m,n]; omega
  have rp : ps P=infinity (pRat p)*(T:L)^m := reflect_at_infinity p m hp
  have rq : ps Q=infinity (pRat q)*(T:L)^n := reflect_at_infinity q n le_rfl
  have Qn : Q.constantCoeff≠0 := by
    change ((q.reflect n:S)).constantCoeff≠0
    rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe,coeff_reflect,
      revAt_le (Nat.zero_le _),Nat.sub_zero]
    change q.coeff q.natDegree≠0
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr qn
  obtain ⟨I,inv⟩ := ps_inverse Q Qn
  have d : infinity (pRat q)≠0 := (_root_.map_ne_zero infinity).2 (RatFunc.algebraMap_ne_zero qn)
  have power : (T:L)^n=(T:L)^m*(T:L)^k := by rw [←pow_add,nk]
  refine ⟨P*I,?_⟩
  rw [map_div₀]
  calc
    _ = (ps P/ps Q)*(T:L)^k := by
      rw [rp,rq,power]
      field_simp [d,T_nonzero]
    _ = _ := by rw [div_eq_mul_inv,inv,ps_mul]; ring

/-- In a chosen Laurent coordinate, the imaginary coefficient is divisible
by `t` in the power-series lattice. The equation for `y²` makes this a subring
when its product with `t²` is a power series. -/
private def regularPairs (e : RatFunc K →ₐ[K] L) (t : L) (g : S)
    (hg : e (pRat (monicModel K))*t^2=ps g) : Subring (ScaledPair K) where
  carrier := {z | ∃ a b : S, e z.re=ps a ∧ e z.im=t*ps b}
  zero_mem' := ⟨0,0,by simp,by simp⟩
  one_mem' := ⟨1,0,by simp [QuadraticAlgebra.re_one],by simp [QuadraticAlgebra.im_one]⟩
  add_mem' := by
    rintro z w ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩
    refine ⟨a+c,b+d,?_,?_⟩
    · simp only [QuadraticAlgebra.re_add,map_add,ha,hc]
    · simp only [QuadraticAlgebra.im_add,map_add,hb,hd,mul_add]
  mul_mem' := by
    rintro z w ⟨a,b,ha,hb⟩ ⟨c,d,hc,hd⟩
    refine ⟨a*c+g*b*d,a*d+b*c,?_,?_⟩
    · simp only [QuadraticAlgebra.re_mul,map_add,map_mul,ha,hc,hb,hd]
      linear_combination (ps b*ps d)*hg
    · simp only [QuadraticAlgebra.im_mul,zero_mul,add_zero,map_add,map_mul,ha,hc,hb,hd]
      ring
  neg_mem' := by
    rintro z ⟨a,b,ha,hb⟩
    exact ⟨-a,-b,by simpa only [QuadraticAlgebra.re_neg,map_neg] using congrArg Neg.neg ha,
      by simpa only [QuadraticAlgebra.im_neg,map_neg,mul_neg] using congrArg Neg.neg hb⟩

omit [CharZero K] in
private theorem constant_regular (e : RatFunc K →ₐ[K] L) (t : L) (g : S)
    (hg : e (pRat (monicModel K))*t^2=ps g) (c : K) :
    constantPair c∈regularPairs e t g hg := by
  refine ⟨PowerSeries.C c,0,?_,?_⟩
  · change e (RatFunc.C c)=_
    exact (e.commutes c).trans (psAlg.commutes c).symm
  · change e 0=t*ps 0
    simp

private abbrev infinityG : S :=
  PowerSeries.X*((monicModel K).reflect 5:S)

private theorem infinity_eq : infinity (pRat (monicModel K))*((T:L)^3)^2 =
    ps (infinityG (K:=K)) := by
  rw [show (infinityG (K:=K))=PowerSeries.X*((monicModel K).reflect 5:S) from rfl,
    ps_mul,show ps (PowerSeries.X:S)=(T:L) from HahnSeries.ofPowerSeries_X,
    reflect_at_infinity _ 5 (monicModel_degree K).le,
    ←pow_mul,show 3*2=5+1 by decide,pow_add,pow_one]
  ring

set_option maxHeartbeats 650000 in
/-- The two Laurent components at infinity follow from the exact norm
degree of the numerator for this principal relation. -/
theorem ExactAnchor43.scaledLog_infinity (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=curve.eval x) (yn : y≠0)
    {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m)
    {z : Affine}
    (repr : (f:FunctionField)=algebraMap Affine FunctionField z/
      algebraMap Affine FunctionField (A.denominator x m k))
    (c : Kˣ) (j : ℕ) :
    let p := (anchorSupport A.numerator.exact.u translatedSeed.u x)^
      (k.toNat+(-k).toNat+(m.toNat+(-m).toNat))
    let W := scaledLog z p c j
    ∃ U V : S, infinity W.re=ps U ∧ infinity W.im=(T:L)^3*ps V := by
  intro p W
  have D : A.denominator x m k=base p := by
    change (base _) ^ _=base (_ ^ _)
    exact (map_pow (algebraMap ℚ[X] Affine) _ _).symm
  have pn : p≠0 := by
    intro E
    rw [D,E,show base (0:ℚ[X])=0 from map_zero (algebraMap ℚ[X] Affine),
      map_zero,div_zero] at repr
    exact f.ne_zero repr
  obtain ⟨dr,di⟩ := A.principal_weight_bound h yn rel repr
  have dp : p.natDegree=(anchorSupport A.numerator.exact.u translatedSeed.u x).natDegree*
      (k.toNat+(-k).toNat+(m.toNat+(-m).toNat)) := by
    dsimp [p]
    rw [natDegree_pow]
    ac_rfl
  change z.re.natDegree≤_ at dr
  change z.im≠0 → 5+2*z.im.natDegree≤_ at di
  let q := scaledPolynomial K p
  let b := C ((4620:ℚ)^2)⁻¹*z.im
  have ib : (scaledPolynomial K b).natDegree=z.im.natDegree := by
    rw [scaled_degree]
    exact natDegree_C_mul (by norm_num)
  have Hb (hn : scaledPolynomial K b≠0) : (scaledPolynomial K b).natDegree+3≤q.natDegree := by
    have H : z.im≠0 := by
      intro Z
      apply hn
      simp [b,Z,scaledPolynomial]
    have I := di H
    change _≤(scaledPolynomial K p).natDegree
    rw [ib,scaled_degree,dp]
    omega
  obtain ⟨U,hu⟩ := fraction_at_infinity (scaledPolynomial K z.re) q (scaled_ne_zero pn) 0 (by
    intro _
    change (scaledPolynomial K z.re).natDegree+0≤(scaledPolynomial K p).natDegree
    rw [scaled_degree,scaled_degree,add_zero,dp]
    exact dr)
  obtain ⟨V,hv⟩ := fraction_at_infinity (scaledPolynomial K b) q (scaled_ne_zero pn) 3 Hb
  let R := regularPairs (K:=K) infinity ((T:L)^3) infinityG infinity_eq
  have P : scaledPrincipalPair K z p∈R := by
    refine ⟨U,V,?_,hv⟩
    change infinity (pRat (scaledPolynomial K z.re)/pRat q)=ps U
    simpa only [pow_zero,one_mul] using hu
  have arg := R.sub_mem (R.mul_mem P (constant_regular infinity ((T:L)^3) infinityG infinity_eq
    ((c:K)⁻¹))) R.one_mem
  change W∈R
  change (logPartial j).eval₂ (constantPair.comp (Rat.castHom K))
    (scaledPrincipalPair K z p*constantPair ((c:K)⁻¹)-1)∈R
  generalize logPartial j = log
  induction log using Polynomial.induction_on' with
  | add v w hv hw => rw [eval₂_add]; exact R.add_mem hv hw
  | monomial n a =>
    rw [eval₂_monomial]
    simpa only [RingHom.comp_apply] using
      R.mul_mem (constant_regular infinity ((T:L)^3) infinityG infinity_eq ((Rat.castHom K) a)) (R.pow_mem arg n)

/-- Infinity contributes zero to the scaled global residue sum for each
of the two holomorphic forms, with any permitted normalized chart. -/
theorem ExactAnchor43.scaledLog_infinity_summand (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=curve.eval x) (yn : y≠0)
    {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m)
    {z : Affine}
    (repr : (f:FunctionField)=algebraMap Affine FunctionField z/
      algebraMap Affine FunctionField (A.denominator x m k))
    (c : Kˣ) (j : ℕ) (a b : K) {U : L} (hU : U≠0) :
    let p := (anchorSupport A.numerator.exact.u translatedSeed.u x)^
      (k.toNat+(-k).toNat+(m.toNat+(-m).toNat))
    let W := scaledLog z p c j
    residue (sheet (squareSubst (infinity W.re)) (squareSubst (infinity W.im))
      (squareSubst (infinity (pRat (C a+C b*X))))
      (((T:L)^5)⁻¹*squareSubst U) *(-2/T^3))=0 := by
  intro p W
  rw [ramified_infinity_trace _ _ _ hU]
  obtain ⟨_,B,_,BI⟩ := A.scaledLog_infinity h yn rel repr c j
  change infinity W.im=(T:L)^3*ps B at BI
  let J := PowerSeries.C a*PowerSeries.X+PowerSeries.C b
  have E : infinity (W.im*pRat (C a+C b*X))=(T:L)^2*ps (B*J) := by
    rw [map_mul,BI,ps_mul,←linear_at_infinity a b]
    ring
  rw [resInfinity_apply,E,←RatFunc.single_one_eq_pow 2,HahnSeries.coeff_single_mul,one_mul,
    ps_coeff_neg _ (by decide),neg_zero]

/-- Apply the quintic residue theorem to the actual scaled coefficient pair.
The infinity summand has already been eliminated by the degree proof. -/
theorem ExactAnchor43.scaledLog_finite_global_sum [IsAlgClosed K] (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=curve.eval x) (yn : y≠0)
    {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m)
    {z : Affine}
    (repr : (f:FunctionField)=algebraMap Affine FunctionField z/
      algebraMap Affine FunctionField (A.denominator x m k))
    (c : Kˣ) (j : ℕ) (a b : K) (s : Finset K) :
    let p := (anchorSupport A.numerator.exact.u translatedSeed.u x)^
      (k.toNat+(-k).toNat+(m.toNat+(-m).toNat))
    let W := scaledLog z p c j
    let B := pRat (C a+C b*X)
    (W.im*B).denom.roots.toFinset⊆s →
    ∃ Y : K → S,
      (∀ q, (Y q).constantCoeff≠0 ∧
        if (monicModel K).eval q=0 then
          ((T:L)*squareSubst (ps (Y q)))^2=squareSubst (finite q (pRat (monicModel K)))
        else (ps (Y q))^2=finite q (pRat (monicModel K))) ∧
      (∑ q∈s, fibreResidue W.re W.im B q (decide ((monicModel K).eval q=0)) (ps (Y q)))=0 := by
  classical
  intro p W B hs
  obtain ⟨Y,U,hY,⟨U₀,_⟩,E⟩ := scaled_residue_sum W.re W.im B s hs
  refine ⟨Y,hY,?_⟩
  have Un : ps U≠0 := ps_ne_of_constant (by rw [U₀]; exact one_ne_zero)
  have infinity_zero := A.scaledLog_infinity_summand h yn rel repr c j a b Un
  change residue (sheet (squareSubst (infinity W.re)) (squareSubst (infinity W.im))
    (squareSubst (infinity B)) (((T:L)^5)⁻¹*squareSubst (ps U)) *(-2/T^3))=0 at infinity_zero
  rw [infinity_zero,add_zero] at E
  exact E

#print axioms ExactAnchor43.scaledLog_infinity
#print axioms ExactAnchor43.scaledLog_infinity_summand
#print axioms ExactAnchor43.scaledLog_finite_global_sum

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel
