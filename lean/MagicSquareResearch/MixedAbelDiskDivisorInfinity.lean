import MagicSquareResearch.MixedAbelDiskDivisorFinite
import MagicSquareResearch.MixedAbelDiskDivisorPuncture
import Mathlib.Algebra.Polynomial.Reverse

/-! Transport on the punctured infinity disk. Inverting the center
parameter makes the original affine coordinates regular. -/
namespace MagicSquareCenter.MixedAbelDiskDivisor

open Polynomial MixedCantorLog MixedAbelKernel MixedChabautyDisk MixedAbelRelation
open MixedCantorGeometry (Affine mumford)
open MixedAbelSpecialization (clear_rational_relation)
open scoped PowerSeries
noncomputable section

local instance primeSevenAtDivisorInfinity : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "T" => (PowerSeries.X : Series)

structure InfinityChart where
  v : Series
  v0 : v.constantCoeff=0
  equation : aeval v (infinityPolynomial O)=T^2

def psIn : Series →+* Punctured := puncture.comp includeSeries
def scIn : ℚ →+* Punctured := puncture.comp rationalScalar

def unramifiedFactor (S : InfinityChart) : Series :=
  1-16*S.v+126*S.v^2+80*S.v^3+S.v^4

theorem unramifiedUnit (S : InfinityChart) : IsUnit (unramifiedFactor S) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  simpa only [unramifiedFactor,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,S.v0,
    zero_pow (by decide : 2≠0),zero_pow (by decide : 3≠0),zero_pow (by decide : 4≠0),
    mul_zero,sub_zero,add_zero] using (isUnit_one : IsUnit (1:O))

theorem reciprocal_eq (S : InfinityChart) :
    S.v*unramifiedFactor S=T^2 := by
  have E := S.equation
  simp only [infinityPolynomial,map_add,map_sub,map_mul,map_pow,aeval_X,map_one,map_ofNat] at E
  simpa only [unramifiedFactor,mul_comm S.v] using E

private theorem parameter_unit :
    IsUnit (psIn T) := by
  have E : factor 0=includeSeries T := by simp [factor]
  rw [←show puncture (factor 0)=psIn T from congrArg puncture E]
  exact IsLocalization.Away.algebraMap_isUnit (S:=Punctured) (factor 0)

private theorem reciprocal_v_unit (S : InfinityChart) : IsUnit (psIn S.v) := by
  have E := congrArg psIn (reciprocal_eq S)
  rw [map_mul,map_pow] at E
  exact isUnit_of_mul_isUnit_left (E.symm ▸ parameter_unit.pow 2)

def xInfinity (S : InfinityChart) : Punctured := ↑(reciprocal_v_unit S).unit⁻¹
def yInfinity (S : InfinityChart) : Punctured := psIn T * (xInfinity S)^3

theorem vx (S : InfinityChart) : psIn S.v*xInfinity S=1 := by
  let u := (reciprocal_v_unit S).unit
  change psIn S.v * (↑u⁻¹ : Punctured)=1
  have E : (u:Punctured)=psIn S.v := (reciprocal_v_unit S).unit_spec
  rw [←E,Units.mul_inv]

private theorem xInfinity_unit (S : InfinityChart) : IsUnit (xInfinity S) :=
  ((reciprocal_v_unit S).unit⁻¹).isUnit

def evalInfinity (S : InfinityChart) : ℚ[X] →+* Punctured :=
  eval₂RingHom scIn (xInfinity S)

private theorem eval_model_infty (S : InfinityChart) :
    (yInfinity S)^2=evalInfinity S curve := by
  let v := psIn S.v
  let x := xInfinity S
  let z := psIn T
  have R := congrArg psIn (reciprocal_eq S)
  simp only [unramifiedFactor,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat] at R
  change v*(1-16*v+126*v^2+80*v^3+v^4)=z^2 at R
  have E : v*x=1 := vx S
  have H : (z*x^3)^2=x^5-16*x^4+126*x^3+80*x^2+x := by
    calc
      _ = z^2*x^6 := by ring
      _ = v*(1-16*v+126*v^2+80*v^3+v^4)*x^6 := by rw [R]
      _ = (v*x)*x^5-16*(v*x)^2*x^4+126*(v*x)^3*x^3+
          80*(v*x)^4*x^2+(v*x)^5*x := by ring
      _ = _ := by rw [E]; simp
  have ec : curve=(X:ℚ[X])^5-C 16*X^4+C 126*X^3+C 80*X^2+X := by
    polynomial_identity
  have evC (q : ℚ) : evalInfinity S (C q)=scIn q := eval₂_C _ _
  have evX : evalInfinity S X=x := eval₂_X _ _
  change (z*x^3)^2=evalInfinity S curve
  rw [ec]
  simpa only [map_add,map_sub,map_mul,map_pow,evC,evX,map_ofNat] using H

def restrictInfinity (S : InfinityChart) : Affine →+* Punctured :=
  letI : Algebra ℚ[X] Punctured := (evalInfinity S).toAlgebra
  (QuadraticAlgebra.lift (R:=ℚ[X]) (a:=curve) (b:=0)
    ⟨yInfinity S,by
      change yInfinity S*yInfinity S=evalInfinity S curve*1+evalInfinity S 0*yInfinity S
      rw [mul_one,map_zero,zero_mul,add_zero,←pow_two,eval_model_infty]⟩).toRingHom

@[simp] private theorem infinity_base (S : InfinityChart) (p : ℚ[X]) :
    restrictInfinity S (MixedCantorGeometry.base p)=evalInfinity S p := by
  let : Algebra ℚ[X] Punctured := (evalInfinity S).toAlgebra
  unfold restrictInfinity
  exact AlgHom.commutes _ p

@[simp] private theorem infinity_Y (S : InfinityChart) :
    restrictInfinity S MixedCantorGeometry.Y=yInfinity S := by
  change (evalInfinity S 0)*1+(evalInfinity S 1)*yInfinity S=yInfinity S
  simp

private theorem infinity_mumford (S : InfinityChart) (A : Chart) :
    (mumford A).map (restrictInfinity S)=
      Ideal.span {evalInfinity S A.u,yInfinity S-evalInfinity S A.v} := by
  simp only [mumford,Ideal.map_span,Set.image_pair,infinity_base,infinity_Y,map_sub]

private theorem scalar_unit (a : ℚ) (an : a≠0) : IsUnit (scIn a) :=
  (isUnit_iff_ne_zero.mpr an).map scIn

private theorem x_sub_unit (S : InfinityChart) (a : O) :
    IsUnit (xInfinity S-puncture (scalar (a:K))) := by
  rw [scalar_integral]
  have E : xInfinity S-psIn (PowerSeries.C a)=xInfinity S*psIn (1-S.v*PowerSeries.C a) := by
    rw [map_sub,map_one,map_mul,mul_sub,mul_one,←mul_assoc,mul_comm (xInfinity S),vx,one_mul]
  change IsUnit (xInfinity S-psIn (PowerSeries.C a))
  rw [E]
  apply (xInfinity_unit S).mul
  apply IsUnit.map
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  simp [S.v0]

private theorem infinity_anchor_unit (S : InfinityChart) {A : Chart} {x₄ y₄ x₂ y₂ : ZMod 49}
    (P : LocalPair A x₄ y₄ x₂ y₂)
    (xo : (ZMod.cast x₄ : ZMod 7)=4) (yo : (ZMod.cast y₄ : ZMod 7)=2)
    (xb : (ZMod.cast x₂ : ZMod 7)=2) (yb : (ZMod.cast y₂ : ZMod 7)=0) :
    (mumford A).map (restrictInfinity S)=⊤ := by
  obtain ⟨pa,pb,_,_⟩ := local_coefficients P xo yo xb yb
  change P.xOrd*P.xBranch=P.a at pa
  change -(P.xOrd+P.xBranch)=P.b at pb
  have H : A.u.map (Rat.castHom K)=(X-C (P.xOrd:K))*(X-C (P.xBranch:K)) := by
    rw [P.u_chart,←pa,←pb,PadicInt.coe_mul,PadicInt.coe_neg,PadicInt.coe_add]
    simp only [poly,add_zero,mul_zero,C_1,mul_one,map_mul,map_neg,map_add]
    ring
  have E : evalInfinity S A.u=
      (xInfinity S-puncture (scalar (P.xOrd:K)))*(xInfinity S-puncture (scalar (P.xBranch:K))) := by
    change A.u.eval₂ ((puncture.comp scalar).comp (Rat.castHom K)) (xInfinity S)=_
    rw [←eval₂_map,H,eval₂_mul,eval₂_sub,eval₂_sub,eval₂_X,eval₂_C,eval₂_C]
    rfl
  rw [infinity_mumford,E]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp))
    ((x_sub_unit S P.xOrd).mul (x_sub_unit S P.xBranch))

private theorem span_unit_left {a b k : Punctured} (u : IsUnit k) :
    (Ideal.span {a*k,b}:Ideal Punctured)=Ideal.span {a,b} := by
  have E : (Ideal.span {a*k}:Ideal Punctured)=Ideal.span {a} := by
    rw [←Ideal.span_singleton_mul_span_singleton,Ideal.span_singleton_eq_top.mpr u,Ideal.mul_top]
  rw [←Set.singleton_union,Ideal.span_union,E,←Ideal.span_union,Set.singleton_union]

private theorem span_unit_right {a b k : Punctured} (u : IsUnit k) :
    (Ideal.span {a,b*k}:Ideal Punctured)=Ideal.span {a,b} := by
  rw [Set.pair_comm a (b*k),span_unit_left u,Set.pair_comm b a]

private theorem infinity_point (S : InfinityChart) {r s : ℚ} (rn : r≠0) {a q : O}
    (ar : (a:K)=(r:K)⁻¹) (qr : (q:K)=(s:K)/(r:K)^3)
    (I : localPointIdeal S.v T a q=scalarIdeal (factor q)) :
    (mumford (pointChart r s)).map (restrictInfinity S)=
      Ideal.span {puncture (factor q)} := by
  let v := psIn S.v
  let x := xInfinity S
  let z := psIn T
  let A := psIn (PowerSeries.C a)
  let Q := psIn (PowerSeries.C q)
  let R := scIn r
  let W := scIn s
  have V : v*x=1 := vx S
  have RA : R*A=1 := by
    change puncture (rationalScalar r)*puncture (includeSeries (PowerSeries.C a))=_
    rw [←map_mul,←scalar_integral,rationalScalar_apply,ar,←map_mul,
      mul_inv_cancel₀ (by exact_mod_cast rn),map_one,map_one]
  have QW : Q=W*A^3 := by
    change puncture (includeSeries (PowerSeries.C q))=
      puncture (rationalScalar s)*(puncture (includeSeries (PowerSeries.C a)))^3
    rw [←map_pow,←map_mul,←scalar_integral,←scalar_integral,rationalScalar_apply,qr,ar,
      ←map_pow,←map_mul,inv_pow,div_eq_mul_inv]
  have E : x-R=(v-A)*(-x*R) := by
    calc
      _ = x*(R*A)-R*(v*x) := by rw [RA,V,mul_one,mul_one]
      _ = _ := by ring
  have H : z*x^3-W=((z-Q)+(v-A)*(-W*(v^2+v*A+A^2)))*x^3 := by
    rw [QW]
    calc
      _ = z*x^3-W*(v*x)^3 := by rw [V,one_pow,mul_one]
      _ = _ := by ring
  have F := congrArg (Ideal.map puncture) I
  change (Ideal.span {includeSeries (S.v-PowerSeries.C a),
    includeSeries (T-PowerSeries.C q)}).map puncture=(Ideal.span {factor q}).map puncture at F
  simp only [Ideal.map_span,Set.image_pair,Set.image_singleton,map_sub,←RingHom.comp_apply] at F
  rw [infinity_mumford]
  change Ideal.span {evalInfinity S (X-C r),yInfinity S-evalInfinity S (C s)}=_
  have hX : evalInfinity S (X-C r)=x-R := by
    change (X-C r).eval₂ scIn x=_
    rw [eval₂_sub,eval₂_X,eval₂_C]
  have hY : evalInfinity S (C s)=W := eval₂_C _ _
  rw [hX,hY]
  change Ideal.span {x-R,z*x^3-W}=_
  rw [E,H,span_unit_left ((xInfinity_unit S).neg.mul (scalar_unit r rn)),
    span_unit_right ((xInfinity_unit S).pow 3),Ideal.span_pair_add_left_mul]
  exact F

/-- The actual affine ideal relation on the punctured infinity disk,
where only the reciprocal point factor survives. -/
theorem punctured_infinity_relation (S : InfinityChart)
    (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (hx : 7∣x.den)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h false)^m) :
    ∃ (a b : Affine) (q : O), b≠0 ∧ (q:K)=(y:K)/(x:K)^3 ∧ ‖q‖<1 ∧ q≠0 ∧
      (f : FractionRing Affine)=algebraMap Affine (FractionRing Affine) a /
        algebraMap Affine (FractionRing Affine) b ∧
      (Ideal.span {restrictInfinity S a}:Ideal Punctured)*
          (Ideal.span {puncture (factor q)}:Ideal Punctured)^(-m).toNat =
        (Ideal.span {restrictInfinity S b}:Ideal Punctured)*
          (Ideal.span {puncture (factor q)}:Ideal Punctured)^m.toNat := by
  obtain ⟨a,b,bn,repr,E⟩ := clear_rational_relation h false m n f rel
  obtain ⟨r,q,ra,rq,qs,qn,I⟩ := reciprocal_point_factor h hx S.v S.v0 S.equation
  have xn : x≠0 := by intro H; subst x; simp at hx
  have H := congrArg (Ideal.map (restrictInfinity S)) E
  refine ⟨a,b,q,bn,rq,qs,qn,repr,?_⟩
  simpa only [MixedAbelSpecialization.rationalLeft,MixedAbelSpecialization.rationalRight,
    MixedAbelSpecialization.rationalCenterIdeal,Bool.false_eq_true,if_false,Ideal.map_mul,
    Ideal.map_pow,Ideal.map_top,Ideal.map_span,Set.image_singleton,
    infinity_point S xn ra rq I,
    infinity_anchor_unit S P (by decide) (by decide) (by decide) (by decide),
    infinity_anchor_unit S Q (by decide) (by decide) (by decide) (by decide),
    ←Ideal.one_eq_top,one_mul,mul_one,one_pow] using H

#print axioms punctured_infinity_relation
end
end MagicSquareCenter.MixedAbelDiskDivisor
