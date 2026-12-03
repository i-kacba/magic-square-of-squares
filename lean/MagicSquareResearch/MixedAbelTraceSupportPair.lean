import MagicSquareResearch.MixedAbelTraceSupport
import MagicSquareResearch.MixedAbelBoundary
import MagicSquareResearch.MixedAbelGlobalResidueCharts
import MagicSquareResearch.MixedAbelSpecializationCurve

/-! The two rational coefficients of a finite logarithm after extending
scalars. Its trace denominator is supported on the chosen abscissae. -/
namespace MagicSquareCenter.MixedAbelTraceSupport

open Polynomial MixedCantorLog MixedCantorGeometry MixedAbelRelation
open MixedAbelGlobalResidue (pRat)
open MixedAbelSpecialization (modelPolynomial Coordinate)
open scoped nonZeroDivisors Classical
noncomputable section

variable {K : Type*} [Field K] [CharZero K]

def supportOver (K : Type*) [Field K] [CharZero K] (x : ℚ) : K[X] :=
  (supportPolynomial x).map (Rat.castHom K)

theorem supportOver_monic (x : ℚ) : (supportOver K x).Monic := (support_monic x).map _

theorem curve_model : curve = modelPolynomial ℚ := by
  unfold modelPolynomial
  polynomial_identity

theorem curve_map : curve.map (Rat.castHom K) = modelPolynomial K := by
  rw [curve_model,MixedAbelSpecialization.map_modelPolynomial]

def affineToModel (K : Type*) [Field K] [CharZero K] : Affine →+* Coordinate K where
  toFun z := ⟨z.re.map (Rat.castHom K),z.im.map (Rat.castHom K)⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := QuadraticAlgebra.ext (Polynomial.map_one _) (Polynomial.map_zero _)
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp [curve_map]

@[simp] theorem affineToModel_base (p : ℚ[X]) :
    affineToModel K (base p) = MixedAbelSpecialization.base (p.map (Rat.castHom K)) := by
  apply QuadraticAlgebra.ext <;> simp [affineToModel, base]

/-- The basis 1,y over the rational line. -/
abbrev FunctionPair (K : Type*) [Field K] :=
  QuadraticAlgebra (RatFunc K) (pRat (modelPolynomial K)) 0

def coordToPair : Coordinate K →+* FunctionPair K where
  toFun z := ⟨pRat z.re,pRat z.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := QuadraticAlgebra.ext (map_one _) (map_zero _)
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp

omit [CharZero K] in
@[simp] theorem coordToPair_base (p : K[X]) :
    coordToPair (MixedAbelSpecialization.base p) =
      algebraMap (RatFunc K) (FunctionPair K) (pRat p) := by
  apply QuadraticAlgebra.ext <;> simp [coordToPair]

private theorem affine_norm_ne {z : Affine} (h : z ≠ 0) : z.norm ≠ 0 := by
  intro Z
  have E := QuadraticAlgebra.algebraMap_norm_eq_mul_star z
  rw [Z,map_zero] at E
  exact (mul_eq_zero.mp E.symm).elim h (fun H => h (star_eq_zero.mp H))

private theorem affineToPair_unit (z : Affine⁰) :
    IsUnit ((coordToPair (K:=K)).comp (affineToModel K) z) := by
  apply QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
  apply isUnit_iff_ne_zero.mpr
  have E : (((coordToPair (K:=K)).comp (affineToModel K)) z).norm =
      pRat ((z : Affine).norm.map (Rat.castHom K)) := by
    simp [coordToPair,affineToModel,QuadraticAlgebra.norm_def,curve_map,map_sub,map_mul]
  rw [E]
  exact RatFunc.algebraMap_ne_zero (Polynomial.map_ne_zero
    (affine_norm_ne (mem_nonZeroDivisors_iff_ne_zero.mp z.2)))

/-- The scalar extension and localization of the actual rational function. -/
def functionToPair (K : Type*) [Field K] [CharZero K] :
    FractionRing Affine →+* FunctionPair K :=
  IsLocalization.lift (affineToPair_unit (K:=K))

@[simp] theorem functionToPair_affine (z : Affine) :
    functionToPair K (algebraMap Affine (FractionRing Affine) z) =
      coordToPair (affineToModel K z) := IsLocalization.lift_eq _ _

def constantPair : K →+* FunctionPair K :=
  (algebraMap (RatFunc K) (FunctionPair K)).comp ((algebraMap K[X] (RatFunc K)).comp C)

abbrev ModelAway (p : K[X]) := Localization.Away (MixedAbelSpecialization.base p)

omit [CharZero K] in
private theorem pair_base_unit {p : K[X]} (hp : p ≠ 0) :
    IsUnit (coordToPair (MixedAbelSpecialization.base p)) := by
  rw [coordToPair_base]
  exact (isUnit_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero hp)).map
    (algebraMap (RatFunc K) (FunctionPair K))

def modelAwayToPair (p : K[X]) (hp : p ≠ 0) : ModelAway p →+* FunctionPair K :=
  IsLocalization.Away.lift (MixedAbelSpecialization.base p) (pair_base_unit hp)

omit [CharZero K] in
@[simp] theorem modelAwayToPair_coord {p : K[X]} (hp : p ≠ 0) (z : Coordinate K) :
    modelAwayToPair p hp (algebraMap (Coordinate K) (ModelAway p) z) = coordToPair z :=
  IsLocalization.Away.lift_eq _ _ _

omit [CharZero K] in
private theorem pair_mem_of_mul {p : K[X]} (hp : p ≠ 0) {W : FunctionPair K}
    {k : ℕ} {z : Coordinate K}
    (E : W*coordToPair (MixedAbelSpecialization.base (p^k))=coordToPair z) :
    W ∈ (modelAwayToPair p hp).range := by
  let v : Submonoid.powers (MixedAbelSpecialization.base p) :=
    ⟨(MixedAbelSpecialization.base p)^k,⟨k,rfl⟩⟩
  refine ⟨IsLocalization.mk' (ModelAway p) z v,?_⟩
  unfold modelAwayToPair IsLocalization.Away.lift
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  simpa only [v,map_pow,mul_comm] using E.symm

theorem principal_function_pair_mem {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h atZero)^m) :
    functionToPair K (f : FractionRing Affine) ∈
      (modelAwayToPair (supportOver K x) (supportOver_monic x).ne_zero).range := by
  let k := n.toNat+(-n).toNat+(m.toNat+(-m).toNat)
  obtain ⟨z,_,E⟩ := function_mul_left_mem h atZero m n f rel (support_power_mem_left x y atZero m n)
  have H := congrArg (functionToPair K) E
  simp only [map_mul,map_pow,functionToPair_affine,affineToModel_base] at H
  apply pair_mem_of_mul (k:=k) (z:=affineToModel K z) (supportOver_monic x).ne_zero
  simpa only [supportOver,map_pow] using H

/-- (L_N(f/c-1)) in the basis 1,y. -/
def logApprox (f : FractionRing Affine) (c : Kˣ) (N : ℕ) : FunctionPair K :=
  (MixedAbelBoundary.logPartial N).eval₂ (constantPair.comp (Rat.castHom K))
    (functionToPair K f*constantPair ((c : K)⁻¹)-1)

theorem logApprox_pair_mem {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h atZero)^m)
    (c : Kˣ) (N : ℕ) :
    logApprox (f : FractionRing Affine) c N ∈
      (modelAwayToPair (supportOver K x) (supportOver_monic x).ne_zero).range := by
  let p := supportOver K x
  let u := modelAwayToPair p (supportOver_monic x).ne_zero
  have Cmem (a : K) : constantPair a ∈ u.range := by
    refine ⟨algebraMap (Coordinate K) (ModelAway p) (MixedAbelSpecialization.base (C a)),?_⟩
    rw [modelAwayToPair_coord,coordToPair_base]
    rfl
  have V : functionToPair K (f : FractionRing Affine)*constantPair ((c : K)⁻¹)-1 ∈ u.range :=
    u.range.sub_mem (u.range.mul_mem (principal_function_pair_mem h atZero m n f rel) (Cmem _))
      u.range.one_mem
  unfold logApprox
  generalize MixedAbelBoundary.logPartial N = L
  induction L using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add]
    exact u.range.add_mem hp hq
  | monomial i a =>
    rw [eval₂_monomial]
    exact u.range.mul_mem (Cmem _) (u.range.pow_mem V _)

omit [CharZero K] in
/-- Both coefficients have the same polynomial-power denominator. -/
theorem coeffs_of_pair_mem {p : K[X]} (hp : p ≠ 0) {W : FunctionPair K}
    (E : W ∈ (modelAwayToPair p hp).range) :
    ∃ (k : ℕ) (u v : K[X]), W.re=pRat u/pRat (p^k) ∧ W.im=pRat v/pRat (p^k) := by
  obtain ⟨w,hw⟩ := E
  obtain ⟨⟨z,s⟩,eq⟩ := IsLocalization.surj (Submonoid.powers (MixedAbelSpecialization.base p)) w
  obtain ⟨k,hk⟩ := s.property
  have H := congrArg (modelAwayToPair p hp) eq
  simp only [map_mul,modelAwayToPair_coord,hw,←hk,←map_pow,coordToPair_base] at H
  have R := congrArg QuadraticAlgebra.re H
  have I := congrArg QuadraticAlgebra.im H
  have pn : pRat (p^k)≠0 := RatFunc.algebraMap_ne_zero (pow_ne_zero _ hp)
  refine ⟨k,z.re,z.im,(eq_div_iff pn).mpr ?_,(eq_div_iff pn).mpr ?_⟩
  · change W.re*pRat (p^k) + pRat (modelPolynomial K)*W.im*0 = pRat z.re at R
    simpa only [mul_zero,add_zero] using R
  · change (W * algebraMap (RatFunc K) (FunctionPair K) (pRat (p^k))).im = pRat z.im at I
    simpa only [QuadraticAlgebra.im_mul,QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.algebraMap_im,mul_zero,zero_mul,zero_add,add_zero] using I

theorem logApprox_trace_denom {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h atZero)^m)
    (c : Kˣ) (N : ℕ) (A : K[X]) :
    ∃ k : ℕ, ((logApprox (f : FractionRing Affine) c N).im*pRat A).denom ∣
      (supportOver K x)^k := by
  obtain ⟨k,u,v,_,V⟩ := coeffs_of_pair_mem (supportOver_monic x).ne_zero
    (logApprox_pair_mem h atZero m n f rel c N)
  refine ⟨k,?_⟩
  rw [V,div_mul_eq_mul_div,←map_mul]
  exact RatFunc.denom_div_dvd _ _

theorem logApprox_trace_roots {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h atZero)^m)
    (c : Kˣ) (N : ℕ) (A : K[X]) :
    ((logApprox (f : FractionRing Affine) c N).im*pRat A).denom.roots.toFinset ⊆
      (supportOver K x).roots.toFinset := by
  classical
  obtain ⟨k,D⟩ := logApprox_trace_denom h atZero m n f rel c N A
  intro a ha
  have r : (((logApprox (f : FractionRing Affine) c N).im*pRat A).denom).IsRoot a :=
    (mem_roots (RatFunc.denom_ne_zero _)).mp (Multiset.mem_toFinset.mp ha)
  have z : ((supportOver K x)^k).eval a=0 := by
    obtain ⟨q,hq⟩ := D
    rw [hq,eval_mul,r,zero_mul]
  rw [eval_pow] at z
  have S : (supportOver K x).IsRoot a := by
    change (supportOver K x).eval a=0
    by_contra n
    exact (pow_ne_zero k n) z
  exact Multiset.mem_toFinset.mpr ((mem_roots (supportOver_monic x).ne_zero).mpr S)

theorem supportOver_eval_zero (x : ℚ) (a : K) :
    (supportOver K x).eval a=0 ↔
      (eleven.u.map (Rat.castHom K)).eval a=0 ∨
      (seed.u.map (Rat.castHom K)).eval a=0 ∨ a=(x:K) ∨ a=0 := by
  simp [supportOver,supportPolynomial,eval_sub,sub_eq_zero,mul_eq_zero,or_assoc]

#print axioms principal_function_pair_mem
#print axioms logApprox_trace_denom
#print axioms logApprox_trace_roots
#print axioms supportOver_eval_zero

end
end MagicSquareCenter.MixedAbelTraceSupport

