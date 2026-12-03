import MagicSquareResearch.Edge01AbelTraceTransport

/-! Transport of the finite logarithm from the common support localization. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular

open Polynomial Cantor
open MagicSquareCenter.MixedAbelGlobalResidue (pRat)
open MagicSquareCenter.MixedAbelBoundary (logPartial)
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
local notation "F" => DiskField43
local instance : Algebra ℚ F := (diskFrac43.comp rationalScalar43).toAlgebra

def denominatorPolynomial (A : ExactAnchor43) (x : ℚ) (m k : ℤ) : ℚ[X] :=
  (anchorSupport A.numerator.exact.u translatedSeed.u x)^
    (k.toNat+(-k).toNat+(m.toNat+(-m).toNat))

theorem denominator_base (A : ExactAnchor43) (x : ℚ) (m k : ℤ) :
    A.denominator x m k=Edge01Abel.base (denominatorPolynomial A x m k) := by
  unfold ExactAnchor43.denominator denominatorPolynomial
  rw [map_pow]

theorem scaled_denominator_unit (A : ExactAnchor43) {x : ℚ} {t : O} (ht : (t:K)=(x:K)) (m k : ℤ) :
    IsUnit (tracePoly (traceSupport A t) (scalePolynomialHom (denominatorPolynomial A x m k))) := by
  unfold denominatorPolynomial
  rw [map_pow,scaled_support A ht,map_pow,map_mul,map_pow]
  apply IsUnit.pow
  apply IsUnit.mul
  · have u : IsUnit ((4620:K)⁻¹) := isUnit_iff_ne_zero.mpr (by norm_num)
    exact (u.map ((tracePoly (traceSupport A t)).comp C)).pow 6
  · exact IsLocalization.Away.algebraMap_isUnit _

abbrev LocalPair (q : K[X]) :=
  QuadraticAlgebra (TraceAway q) (tracePoly q (monicModel K)) 0

def localConstant (q : K[X]) : K →+* LocalPair q :=
  (algebraMap (TraceAway q) (LocalPair q)).comp ((tracePoly q).comp C)

def localPrincipal {q : K[X]} (z : Affine) (p : ℚ[X])
    (hd : IsUnit (tracePoly q (scalePolynomialHom p))) : LocalPair q :=
  ⟨tracePoly q (scalePolynomialHom z.re)*↑hd.unit⁻¹,
    tracePoly q (scalePolynomialHom (C ((4620:ℚ)^2)⁻¹*z.im))*↑hd.unit⁻¹⟩

def localLog {q : K[X]} (z : Affine) (p : ℚ[X]) (c : Kˣ) (j : ℕ)
    (hd : IsUnit (tracePoly q (scalePolynomialHom p))) : LocalPair q :=
  (logPartial j).eval₂ ((localConstant q).comp (Rat.castHom K))
    (localPrincipal z p hd*localConstant q ((c:K)⁻¹)-1)

def pairRational {q : K[X]} (qn : q≠0) : LocalPair q →+* ScaledPair K where
  toFun z := ⟨traceRational qn z.re,traceRational qn z.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := QuadraticAlgebra.ext (map_one _) (map_zero _)
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by
    apply QuadraticAlgebra.ext <;>
      simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,map_mul,map_add,map_zero,traceRational_poly]

theorem pairLocalLog_rational {q : K[X]} (qn : q≠0) (z : Affine) (p : ℚ[X]) (c : Kˣ) (j : ℕ)
    (hd : IsUnit (tracePoly q (scalePolynomialHom p))) :
    pairRational qn (localLog z p c j hd)=scaledLog z p c j := by
  have inv : traceRational qn (↑hd.unit⁻¹:TraceAway q)=(pRat (scaledPolynomial K p))⁻¹ := by
    have H := congrArg (traceRational qn) (Units.inv_mul hd.unit)
    rw [map_mul,map_one,IsUnit.unit_spec,traceRational_poly] at H
    change traceRational qn (↑hd.unit⁻¹:TraceAway q)*pRat (scaledPolynomial K p)=1 at H
    have N : pRat (scaledPolynomial K p)≠0 := by
      intro E
      rw [E,mul_zero] at H
      exact zero_ne_one H
    exact ((eq_div_iff N).mpr H).trans (one_div _)
  have E : pairRational qn (localPrincipal z p hd)=scaledPrincipalPair K z p := by
    apply QuadraticAlgebra.ext
    · change traceRational qn (tracePoly q (scalePolynomialHom z.re)*↑hd.unit⁻¹)=_
      rw [map_mul,traceRational_poly,inv]
      simp only [scaledPrincipalPair,scalePolynomial_apply,div_eq_mul_inv]
    · change traceRational qn (tracePoly q (scalePolynomialHom (C ((4620:ℚ)^2)⁻¹*z.im))*↑hd.unit⁻¹)=_
      rw [map_mul,traceRational_poly,inv]
      simp only [scaledPrincipalPair,scalePolynomial_apply,div_eq_mul_inv]
  have C₀ (a : K) :
      pairRational qn (localConstant q a)=algebraMap (RatFunc K) (ScaledPair K) (pRat (C a)) := by
    apply QuadraticAlgebra.ext
    · show traceRational qn (tracePoly q (C a))=_
      exact traceRational_poly _ _
    · show traceRational qn 0=0
      exact map_zero _
  rw [localLog,hom_eval₂,map_sub,map_mul,map_one,E,C₀,scaledLog]
  congr 1
  apply RingHom.ext
  intro a
  exact C₀ ((Rat.castHom K) a)

variable {q : K[X]} {B : Type*} [CommRing B]

def localEvaluation (e : TraceAway q →+* B) (Y : B)
    (hy : Y^2=e (tracePoly q (monicModel K))) : LocalPair q →+* B where
  toFun z := e z.re+e z.im*Y
  map_zero' := by simp
  map_one' := by simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  map_add' z w := by simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,map_add]; ring
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,add_zero,map_mul,map_add]
    linear_combination -(e z.im*e w.im)*hy

theorem eval_local_constant (e : TraceAway q →+* B) (Y : B)
    (hy : Y^2=e (tracePoly q (monicModel K))) (a : K) :
    localEvaluation e Y hy (localConstant q a)=e (tracePoly q (C a)) := by
  change e (tracePoly q (C a))+e 0*Y=_
  rw [map_zero,zero_mul,add_zero]

variable {r : Radius} (S : FiniteDisk43) (rs : r.val<1)
  (uq : IsUnit (q.eval₂ scalar (scaledAbscissa rs S.x)))

def diskLocalEvaluation : LocalPair q →+* F :=
  localEvaluation (scaledDiskEval S rs uq) (diskFrac43 (scaledOrdinate S)) (by
    rw [scaledDiskEval_poly,←map_pow,scaled_bounded_curve])

def annularLocalEvaluation : LocalPair q →+* Series r :=
  localEvaluation (traceAnnular (scaledAbscissa rs S.x) uq) (disk rs (scaledOrdinate S)) (by
    rw [traceAnnular_poly,←map_pow,scaled_bounded_curve,scaled_eval_annular])

theorem scaled_eval_pair_rep (u : LocalPair q) :
    Rep rs (diskLocalEvaluation S rs uq u) (annularLocalEvaluation S rs uq u) := by
  exact (scaled_eval_rep S rs uq u.re).add ((scaled_eval_rep S rs uq u.im).mul (Rep.regular _))

private theorem scaled_numerator (z : Affine) :
    scaledBoundedEval S (scalePolynomialHom z.re) +
      scaledBoundedEval S (scalePolynomialHom (C ((4620:ℚ)^2)⁻¹*z.im))*scaledOrdinate S=
        S.restrict z := by
  have repr : z=Edge01Abel.base z.re+Edge01Abel.base z.im*ordinate := by
    apply QuadraticAlgebra.ext <;>
      simp [Edge01Abel.base,ordinate,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  have T := congrArg S.restrict repr
  simp only [map_add,map_mul,S.restrict_Y] at T
  have C₀ : S.restrict (Edge01Abel.base (C ((4620:ℚ)^2)⁻¹))=diskScalar43 (((4620:K)^2)⁻¹) := by
    rw [S.restrict_base]
    change (C ((4620:ℚ)^2)⁻¹).eval₂ rationalScalar43 (includeSeries43 S.x)=_
    rw [eval₂_C]
    unfold rationalScalar43
    simp only [RingHom.comp_apply,map_inv₀,map_pow,map_ofNat]
  rw [scaled_eval,scaled_eval,map_mul,map_mul,C₀,scaledOrdinate,←map_pow] 
  rw [T]
  have D : diskScalar43 (((4620:K)^2)⁻¹)*diskScalar43 ((4620:K)^2)=1 := by
    rw [←map_mul,inv_mul_cancel₀ (by norm_num),map_one]
  linear_combination (S.restrict (Edge01Abel.base z.im)*includeSeries43 S.y)*D

theorem disk_eval_principal (z : Affine) (p : ℚ[X]) (hd : IsUnit (tracePoly q (scalePolynomialHom p))) :
    diskLocalEvaluation S rs uq (localPrincipal z p hd)=
      diskFrac43 (S.restrict z)/diskFrac43 (S.restrict (Edge01Abel.base p)) := by
  let e := scaledDiskEval S rs uq
  have H := congrArg e (Units.inv_mul hd.unit)
  rw [map_mul,map_one,IsUnit.unit_spec,scaledDiskEval_poly,scaled_eval] at H
  have nz : diskFrac43 (S.restrict (Edge01Abel.base p))≠0 := by
    intro E
    rw [E,mul_zero] at H
    exact zero_ne_one H
  have inv : e (↑hd.unit⁻¹:TraceAway q)=(diskFrac43 (S.restrict (Edge01Abel.base p)))⁻¹ :=
    ((eq_div_iff nz).mpr H).trans (one_div _)
  change e (tracePoly q (scalePolynomialHom z.re)*↑hd.unit⁻¹)+
    e (tracePoly q (scalePolynomialHom (C ((4620:ℚ)^2)⁻¹*z.im))*↑hd.unit⁻¹)*
      diskFrac43 (scaledOrdinate S)=_
  rw [map_mul,map_mul,inv,div_eq_mul_inv,←scaled_numerator S z,map_add,map_mul]
  simp only [e,scaledDiskEval_poly,map_mul]
  ring

theorem disk_eval_constant (a : K) :
    diskLocalEvaluation S rs uq (localConstant q a)=embedScalar a := by
  rw [diskLocalEvaluation,eval_local_constant,scaledDiskEval_poly]
  change diskFrac43 ((C a).eval₂ diskScalar43 _)=_
  rw [eval₂_C]
  rfl

/-- This is the actual normalized rational logarithm in the disk field,
with the same numerator, denominator and constant as the global trace. -/
theorem localLog_disk_rep (z : Affine) (p : ℚ[X]) (c : Kˣ) (j : ℕ)
    (hd : IsUnit (tracePoly q (scalePolynomialHom p))) :
    Rep rs (aeval (normalizedDisk S z (Edge01Abel.base p) c-1) (logPartial j))
      (annularLocalEvaluation S rs uq (localLog z p c j hd)) := by
  have E : diskLocalEvaluation S rs uq (localLog z p c j hd)=
      aeval (normalizedDisk S z (Edge01Abel.base p) c-1) (logPartial j) := by
    have C₀ : (diskLocalEvaluation S rs uq).comp ((localConstant q).comp (Rat.castHom K))=
        algebraMap ℚ F := RingHom.ext_rat _ _
    rw [localLog,hom_eval₂,C₀,map_sub,map_mul,map_one,disk_eval_principal,disk_eval_constant,aeval_def]
    rw [normalizedDisk,map_inv₀,←div_eq_mul_inv]
  rw [←E]
  exact scaled_eval_pair_rep S rs uq _

#print axioms pairLocalLog_rational
#print axioms localLog_disk_rep

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular
