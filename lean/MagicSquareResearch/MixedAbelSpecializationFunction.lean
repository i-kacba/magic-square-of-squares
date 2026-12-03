import MagicSquareResearch.MixedAbelSpecializationBaseChange
import MagicSquareResearch.MixedAbelSpecializationCompanions
import MagicSquareResearch.MixedAbelSpecializationAway

/-! Specialize the actual cleared relation in either disk. -/
namespace MagicSquareCenter.MixedAbelSpecialization

open Polynomial MixedCantorLog
open MixedCantorGeometry (Affine mumford)
open MixedAbelRelation (anchor diskDivisor pointChart)
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FractionRing Generic
local notation "inc" => (PadicInt.Coe.ringHom : O →+* K)
local notation "j" => algebraMap Integral Generic

private structure PrimitiveIdeal where
  ideal : Ideal Integral
  opposite : Ideal Integral
  generator : Integral
  product : ideal*opposite = Ideal.span {generator}
  nonzero : reduction generator≠0

private def PrimitiveIdeal.mul (A B : PrimitiveIdeal) : PrimitiveIdeal where
  ideal := A.ideal*B.ideal
  opposite := A.opposite*B.opposite
  generator := A.generator*B.generator
  product := by rw [mul_mul_mul_comm,A.product,B.product,Ideal.span_singleton_mul_span_singleton]
  nonzero := by rw [map_mul]; exact mul_ne_zero A.nonzero B.nonzero

private def PrimitiveIdeal.pow (A : PrimitiveIdeal) (n : ℕ) : PrimitiveIdeal where
  ideal := A.ideal^n
  opposite := A.opposite^n
  generator := A.generator^n
  product := by rw [←mul_pow,A.product,Ideal.span_singleton_pow]
  nonzero := by rw [map_pow]; exact pow_ne_zero _ A.nonzero

private def chartLift {A : Chart} {r s t u : ZMod 49}
    (P : LocalPair A r s t u) (valid : Valid A) : PrimitiveIdeal :=
  ⟨liftedChart P,chartIdeal (poly [P.a,P.b,1]) (-(poly [P.c,P.d])),
    base (poly [P.a,P.b,1]),(liftedChart_companion P valid).1,(liftedChart_companion P valid).2⟩

private theorem chartLift_generic {A : Chart} {r s t u : ZMod 49}
    (P : LocalPair A r s t u) (valid : Valid A) :
    (chartLift P valid).ideal.map j = (mumford A).map rationalToGeneric := by
  exact (liftedChart_generic P).trans (rational_mumford_generic A).symm

private def pointLift (r s : O) (onCurve : s^2=(modelPolynomial O).eval r) : PrimitiveIdeal := by
  let u : O[X] := X-C r
  let v : O[X] := C s
  have good (n : ℕ) (cop : Nat.Coprime 7 n) : IsUnit (n : O) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr cop)
  have dv : u ∣ modelPolynomial O-v^2 := by
    apply dvd_iff_isRoot.mpr
    change eval r (modelPolynomial O-v^2)=0
    simp [v,←onCurve]
  refine ⟨pointIdeal r s,chartIdeal u (-v),base u,
    chart_companion (good 2 (by decide)) (good 909312 (by decide)) dv,?_⟩
  intro E
  have H := congrArg QuadraticAlgebra.re E
  change u.map residue7 = 0 at H
  exact ((monic_X_sub_C r).map residue7).ne_zero H

private theorem point_generic (x y : ℚ) :
    (mumford (pointChart x y)).map rationalToGeneric = pointIdeal (x : K) (y : K) := by
  rw [rational_mumford_generic]
  simp [pointChart,pointIdeal]

private theorem branch_generic :
    (mumford branch).map rationalToGeneric = pointIdeal (0 : K) 0 := by
  rw [rational_mumford_generic]
  simp [branch,pointIdeal]

private theorem lift_point_curve {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    {r s : O} (hr : inc r = (x : K)) (hs : inc s = (y : K)) :
    s^2=(modelPolynomial O).eval r := by
  apply (show Function.Injective inc from fun _ _ e => Subtype.ext e)
  have E : (y : K)^2=(x : K)*((x : K)^4-16*(x : K)^3+126*(x : K)^2+80*(x : K)+1) := by
    unfold MixedPairHalf.D at h
    exact_mod_cast h
  simp only [modelPolynomial,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  simp only [map_pow,map_mul,map_sub,map_add,map_ofNat,hr,hs]
  linear_combination E

private theorem reduction_surjective : Function.Surjective reduction := by
  intro z
  have S := Polynomial.map_surjective residue7 (ZMod.ringHom_surjective residue7)
  obtain ⟨a,ha⟩ := S z.re
  obtain ⟨b,hb⟩ := S z.im
  exact ⟨⟨a,b⟩,QuadraticAlgebra.ext ha hb⟩

private theorem zero_case {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (hx : 7∣x.num.natAbs)
    (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    (m n : ℤ) {a b : Integral} (ha : reduction a≠0) (hb : reduction b≠0)
    (E : Ideal.span {j a}*(rationalLeft x y true m n).map rationalToGeneric =
      Ideal.span {j b}*(rationalRight x y true m n).map rationalToGeneric) :
    Associated (reduction a) (reduction b) := by
  obtain ⟨r,s,hr,hs,D⟩ := zero_disk_specialization h hx
  let S := chartLift P seed_valid
  let T := chartLift Q eleven_valid
  let U := pointLift r s (lift_point_curve h hr hs)
  let V := pointLift 0 0 (by simp [modelPolynomial])
  have gs : S.ideal.map j=(mumford seed).map rationalToGeneric := chartLift_generic P seed_valid
  have gt : T.ideal.map j=(mumford eleven).map rationalToGeneric := chartLift_generic Q eleven_valid
  have gu : U.ideal.map j=(mumford (pointChart x y)).map rationalToGeneric := by
    change (pointIdeal r s).map (coefficientMap inc) = _
    rw [map_pointIdeal,hr,hs,point_generic]
  have gv : V.ideal.map j=(mumford branch).map rationalToGeneric := by
    change (pointIdeal (0:O) 0).map (coefficientMap inc) = _
    rw [branch_generic,map_pointIdeal]
    simp
  have st : T.ideal.map reduction=S.ideal.map reduction := anchor_same_reduction P Q
  have uv : U.ideal.map reduction=V.ideal.map reduction := by
    change (pointIdeal r s).map reduction=(pointIdeal (0:O) 0).map reduction
    rw [D,reduction,map_pointIdeal]
    simp
  let I := ((T.pow n.toNat).mul (S.pow (-n).toNat)).mul
    ((V.pow m.toNat).mul (U.pow (-m).toNat))
  let J := ((S.pow n.toNat).mul (T.pow (-n).toNat)).mul
    ((U.pow m.toNat).mul (V.pow (-m).toNat))
  have bal : I.ideal.map reduction=J.ideal.map reduction := by
    simp only [I,J,PrimitiveIdeal.mul,PrimitiveIdeal.pow,Ideal.map_mul,Ideal.map_pow,st,uv]
  have generic : (Ideal.span {a}*I.ideal).map j = (Ideal.span {b}*J.ideal).map j := by
    simp only [I,J,PrimitiveIdeal.mul,PrimitiveIdeal.pow,Ideal.map_mul,Ideal.map_pow,Ideal.map_span,
      Set.image_singleton,gs,gt,gu,gv]
    simpa only [rationalLeft,rationalRight,rationalCenterIdeal,if_true,Ideal.map_mul,Ideal.map_pow]
      using E
  exact associated_reduction_of_relation reduction uniformizer_ne_zero reduction_kernel
    I.product J.product I.nonzero J.nonzero ha hb bal generic

private theorem infinity_case {x y : ℚ} (hx : 7∣x.den)
    (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    (m n : ℤ) {a b : Integral} (ha : reduction a≠0) (hb : reduction b≠0)
    (E : Ideal.span {j a}*(rationalLeft x y false m n).map rationalToGeneric =
      Ideal.span {j b}*(rationalRight x y false m n).map rationalToGeneric) :
    Associated (reduction a) (reduction b) := by
  let S := chartLift P seed_valid
  let T := chartLift Q eleven_valid
  let I := (T.pow n.toNat).mul (S.pow (-n).toNat)
  let J := (S.pow n.toNat).mul (T.pow (-n).toNat)
  let H := (pointIdeal (x:K) (y:K)).comap j
  have gs : S.ideal.map j=(mumford seed).map rationalToGeneric := chartLift_generic P seed_valid
  have gt : T.ideal.map j=(mumford eleven).map rationalToGeneric := chartLift_generic Q eleven_valid
  have gh : H.map j=(mumford (pointChart x y)).map rationalToGeneric := by
    change ((pointIdeal (x:K) (y:K)).under Integral).map j = _
    rw [IsLocalization.map_under (Submonoid.powers uniformizer),point_generic]
  have hd : H.map reduction=⊤ := infinity_disk_specialization (y:K) hx
  have one : (1:Special) ∈ H.map reduction := by simp [hd]
  obtain ⟨w,wh,wr⟩ := (Ideal.mem_map_iff_of_surjective reduction reduction_surjective).mp one
  have st : T.ideal.map reduction=S.ideal.map reduction := anchor_same_reduction P Q
  have bal : I.ideal.map reduction=J.ideal.map reduction := by
    simp only [I,J,PrimitiveIdeal.mul,PrimitiveIdeal.pow,Ideal.map_mul,Ideal.map_pow,st]
  have generic : ((Ideal.span {a}*I.ideal)*H^(-m).toNat).map j =
      ((Ideal.span {b}*J.ideal)*H^m.toNat).map j := by
    simp only [I,J,PrimitiveIdeal.mul,PrimitiveIdeal.pow,Ideal.map_mul,Ideal.map_pow,Ideal.map_span,
      Set.image_singleton,gs,gt,gh,mul_assoc]
    have center : rationalCenterIdeal false = ⊤ := by simp [rationalCenterIdeal]
    rw [rationalLeft,rationalRight,center,Ideal.top_pow,Ideal.top_pow,Ideal.top_mul,Ideal.mul_top] at E
    simpa only [Ideal.map_mul,Ideal.map_pow,mul_assoc] using E
  by_cases pos : 0 ≤ m
  · have Z : (-m).toNat=0 := by omega
    rw [Z,pow_zero,mul_one] at generic
    apply Associated.symm
    exact associated_reduction_of_away_relation reduction uniformizer_ne_zero reduction_kernel
      J.product I.product J.nonzero I.nonzero hb ha (Ideal.pow_mem_pow wh m.toNat)
      (by rw [map_pow,wr,one_pow]) bal.symm generic.symm
  · have Z : m.toNat=0 := by omega
    rw [Z,pow_zero,mul_one] at generic
    exact associated_reduction_of_away_relation reduction uniformizer_ne_zero reduction_kernel
      I.product J.product I.nonzero J.nonzero ha hb (Ideal.pow_mem_pow wh (-m).toNat)
      (by rw [map_pow,wr,one_pow]) bal generic

/-- The actual principal function in the Abel relation has a normalized
primitive fraction whose residual numerator and denominator are associated. -/
theorem specialize_abel_function {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (disk : if atZero then 7∣x.num.natAbs else 7∣x.den)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f =
      (diskDivisor h atZero)^m) :
    ∃ (c : Kˣ) (a b : Integral), reduction a≠0 ∧ reduction b≠0 ∧
      rationalFunctionToGeneric (f : FractionRing Affine) =
        algebraMap Generic F (base (C (c : K))) *
          (algebraMap Generic F (j a) / algebraMap Generic F (j b)) ∧
      Associated (reduction a) (reduction b) ∧
      ∃ k : ZMod 7, k ≠ 0 ∧
        algebraMap Special (FractionRing Special) (reduction a) /
          algebraMap Special (FractionRing Special) (reduction b) =
        algebraMap Special (FractionRing Special) (base (C k)) := by
  obtain ⟨c,a,b,ha,hb,repr,E⟩ := normalize_abel_relation h atZero m n f rel
  obtain ⟨P⟩ := seed_pair
  obtain ⟨Q⟩ := eleven_pair
  have assoc : Associated (reduction a) (reduction b) := by
    cases atZero
    · exact infinity_case disk P Q m n ha hb E
    · exact zero_case h disk P Q m n ha hb E
  exact ⟨c,a,b,ha,hb,repr,assoc,special_ratio_constant hb assoc⟩

#print axioms specialize_abel_function

end
end MagicSquareCenter.MixedAbelSpecialization

