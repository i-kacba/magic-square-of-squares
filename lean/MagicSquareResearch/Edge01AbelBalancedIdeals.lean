import MagicSquareResearch.Edge01AbelGenericFiber
import MagicSquareResearch.Edge01AbelDiskRelation
import Mathlib.RingTheory.Ideal.Colon

/-! The two sides of the cleared principal relation specialize to the same divisor ideal. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre

open Polynomial Edge01SquareDisk
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]

private theorem good43 : IsCoprime (curvePolynomial O) (curvePolynomial O).derivative := by
  let f := curvePolynomial O
  let a := -(C (13283185300:O)*X^3)+C 2777129939*X
  let b := C (2656637060:O)*X^4-C 2775270513*X^2+C 323680
  have E : a*f+b*f.derivative=C (1631347200:O) := by
    unfold a b f curvePolynomial
    simp only [derivative_sub,derivative_mul,derivative_pow,derivative_X,derivative_ofNat,
      zero_mul,mul_zero,zero_add,sub_zero,add_zero,one_mul,mul_one,map_ofNat,map_natCast]
    ring
  obtain ⟨u,hu⟩ : IsUnit (1631347200:O) := by
    apply unit_of_residue
    rw [map_ofNat]
    decide +kernel
  refine ⟨C (↑u⁻¹:O)*a,C (↑u⁻¹:O)*b,?_⟩
  change (C (↑u⁻¹:O)*a)*f+(C (↑u⁻¹:O)*b)*f.derivative=1
  rw [mul_assoc,mul_assoc,←mul_add,E,←hu,←map_mul,Units.inv_mul,map_one]

/-- The companion remains primitive over the valuation ring. -/
private theorem companion {u v : O[X]} (valid : u∣curvePolynomial O-v^2) :
    chart u v*chart u (-v)=Ideal.span {base u} := by
  obtain ⟨q,hq⟩ := valid
  let a := base u
  let b := Y-base v
  let c := Y+base v
  have h : b*c=a*base q := by
    calc
      _ = Y*Y-(base v)^2 := by dsimp [b,c]; ring
      _ = base (curvePolynomial O-v^2) := by
        rw [map_sub,map_pow,show (Y:Integral)*Y=base (curvePolynomial O) from
          QuadraticAlgebra.omega_mul_omega_eq_mk]
      _ = _ := by rw [hq,map_mul]
  change Ideal.span {a,b}*Ideal.span {a,Y-base (-v)}=Ideal.span {a}
  rw [map_neg,sub_neg_eq_add]
  change Ideal.span {a,b}*Ideal.span {a,c}=Ideal.span {a}
  let I : Ideal Integral := Ideal.span {a,b}*Ideal.span {a,c}
  have ab : a∈(Ideal.span {a,b}:Ideal Integral) := Ideal.subset_span (by simp)
  have ac : a∈(Ideal.span {a,c}:Ideal Integral) := Ideal.subset_span (by simp)
  have bm : b∈(Ideal.span {a,b}:Ideal Integral) := Ideal.subset_span (by simp)
  have cm : c∈(Ideal.span {a,c}:Ideal Integral) := Ideal.subset_span (by simp)
  apply le_antisymm
  · rw [Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    · exact Ideal.mem_span_singleton.mpr ⟨_,h⟩
  · let J : Ideal Integral := Submodule.colon I {a}
    have push {z : Integral} : z*a∈I → z∈J := Submodule.mem_colon_singleton.mpr
    have hu : a∈J := push (Ideal.mul_mem_mul ab ac)
    have hb : b∈J := push (Ideal.mul_mem_mul bm ac)
    have hc : c∈J := push (by simpa only [mul_comm c a] using Ideal.mul_mem_mul ab cm)
    have hqJ : base q∈J := push (by rw [mul_comm,←h]; exact Ideal.mul_mem_mul bm cm)
    have twice : (2:Integral)*base v=c-b := by dsimp [c,b]; ring
    have U : IsUnit (2:Integral) := by
      have U : IsUnit (2:O) := by apply unit_of_residue; rw [map_ofNat]; decide +kernel
      simpa only [RingHom.comp_apply,map_ofNat] using U.map (base.comp C)
    have hv : base v∈J := (J.unit_mul_mem_iff_mem U).mp (by rw [twice]; exact J.sub_mem hc hb)
    have ge : curvePolynomial O=v*v+q*u := by linear_combination hq
    have gd : (curvePolynomial O).derivative=(v.derivative+v.derivative)*v+
        q.derivative*u+u.derivative*q := by
      simp only [ge,derivative_add,derivative_mul]
      ring
    have ga : base (curvePolynomial O)∈J := by
      simp only [ge,map_add,map_mul]
      exact J.add_mem (J.mul_mem_left _ hv) (J.mul_mem_left _ hu)
    have gb : base (curvePolynomial O).derivative∈J := by
      simp only [gd,map_add,map_mul]
      exact J.add_mem (J.add_mem (J.mul_mem_left _ hv) (J.mul_mem_left _ hu)) (J.mul_mem_left _ hqJ)
    obtain ⟨s,t,B⟩ := good43
    have M := congrArg (base : O[X] →+* Integral) B
    rw [map_add,map_mul,map_mul,map_one] at M
    have one : (1:Integral)∈J := M ▸ J.add_mem (J.mul_mem_left _ ga) (J.mul_mem_left _ gb)
    apply Ideal.span_singleton_le_iff_mem I |>.mpr
    simpa only [J,Submodule.mem_colon_singleton,smul_eq_mul,one_mul] using one

structure PrimitiveIdeal where
  ideal : Ideal Integral
  opposite : Ideal Integral
  generator : Integral
  product : ideal*opposite=Ideal.span {generator}
  nonzero : reduction generator≠0

def PrimitiveIdeal.mul (A B : PrimitiveIdeal) : PrimitiveIdeal where
  ideal := A.ideal*B.ideal
  opposite := A.opposite*B.opposite
  generator := A.generator*B.generator
  product := by rw [mul_mul_mul_comm,A.product,B.product,Ideal.span_singleton_mul_span_singleton]
  nonzero := by rw [map_mul]; exact mul_ne_zero A.nonzero B.nonzero

def PrimitiveIdeal.pow (A : PrimitiveIdeal) (n : ℕ) : PrimitiveIdeal where
  ideal := A.ideal^n
  opposite := A.opposite^n
  generator := A.generator^n
  product := by rw [←mul_pow,A.product,Ideal.span_singleton_pow]
  nonzero := by rw [map_pow]; exact pow_ne_zero _ A.nonzero

def liftChart (u v : O[X]) (um : u.Monic) (h : u∣curvePolynomial O-v^2) :
    PrimitiveIdeal := ⟨chart u v,chart u (-v),base u,companion h,by
      intro E
      have R := congrArg QuadraticAlgebra.re E
      change u.map reduce43=0 at R
      exact (um.map reduce43).ne_zero R⟩

def cantorLift (A : Cantor.IntegralChart) : PrimitiveIdeal :=
  liftChart (A.u.map Cantor.integral) (A.v.map Cantor.integral) (A.monic.map _)
    (by simpa only [Polynomial.map_sub,Polynomial.map_pow,Cantor.map_curve] using
      Polynomial.map_dvd Cantor.integral A.valid)

def pointLift (r s : O) (h : s^2=(curvePolynomial O).eval r) : PrimitiveIdeal :=
  liftChart (X-C r) (C s) (monic_X_sub_C r) (dvd_iff_isRoot.mpr (by simp [←h]))

abbrev rationalToGeneric : Affine →+* Generic := coefficientMap (Rat.castHom K)

theorem rationalToGeneric_injective : Function.Injective rationalToGeneric :=
  coefficientMap_injective (f:=Rat.castHom K) Rat.cast_injective

theorem cantorLift_generic (A : Cantor.IntegralChart) :
    (cantorLift A).ideal.map (algebraMap Integral Generic)=
      (Cantor.mumford A.exact).map rationalToGeneric := by
  change (chart (A.u.map Cantor.integral) (A.v.map Cantor.integral)).map (coefficientMap inc) =
    (chart (A.u.map Cantor.rational) (A.v.map Cantor.rational)).map rationalToGeneric
  rw [map_chart,map_chart,Polynomial.map_map,Polynomial.map_map,Polynomial.map_map,Polynomial.map_map]
  have E : inc.comp Cantor.integral=(Rat.castHom K).comp Cantor.rational :=
    RingHom.ext fun _ => rfl
  rw [E]

theorem pointLift_generic {x y : ℚ} {r s : O} {h : s^2=(curvePolynomial O).eval r}
    (rx : (r:K)=(x:K)) (sy : (s:K)=(y:K)) :
    (pointLift r s h).ideal.map (algebraMap Integral Generic)=(pointIdeal x y).map rationalToGeneric := by
  change (chart (X-C r) (C s)).map (coefficientMap inc)=
    (chart (X-C x) (C y)).map rationalToGeneric
  simp only [map_chart,Polynomial.map_sub,map_X,map_C]
  change chart (X-C (r:K)) (C (s:K))=chart (X-C (x:K)) (C (y:K))
  rw [rx,sy]

theorem pointLift_reduce {r s a b : O} {h : s^2=(curvePolynomial O).eval r}
    {h' : b^2=(curvePolynomial O).eval a} (rx : reduce43 r=reduce43 a) (sy : reduce43 s=reduce43 b) :
    (pointLift r s h).ideal.map reduction=(pointLift a b h').ideal.map reduction := by
  change (chart (X-C r) (C s)).map (coefficientMap reduce43)=
    (chart (X-C a) (C b)).map (coefficientMap reduce43)
  simp only [map_chart,Polynomial.map_sub,map_X,map_C,rx,sy]

private theorem translated_u :
    Cantor.integralTranslated.u.map Cantor.integral=(X-C (1:O))*X := by
  change (Cantor.quadratic 0 (-1:Cantor.R)).map Cantor.integral=_
  rw [Cantor.map_quadratic,map_zero,map_neg,map_one]
  simp only [Cantor.quadratic,map_neg,map_one,map_zero,add_zero]
  ring

private theorem translated_v :
    Cantor.integralTranslated.v.map Cantor.integral=C (3:O)*X := by
  change (Cantor.linear 0 (3:Cantor.R)).map Cantor.integral=_
  rw [Cantor.map_linear,map_zero,map_ofNat]
  simp [Cantor.linear]

theorem anchor_same_reduction (A : ExactAnchor43) :
    (cantorLift A.numerator).ideal.map reduction=
      (cantorLift Cantor.integralTranslated).ideal.map reduction := by
  have rx : reduce43 A.x=1 := by rw [←residue_compatible,A.ordinary_x_residue]; decide +kernel
  have rz : reduce43 A.z=0 := by rw [←residue_compatible,A.branch_x_residue]; decide +kernel
  have ry : reduce43 A.y=3 := by rw [←residue_compatible,A.ordinary_y_residue]; decide +kernel
  have rw' : reduce43 A.w=0 := by rw [←residue_compatible,A.branch_y_residue]; decide +kernel
  change (chart (A.numerator.u.map Cantor.integral) (A.numerator.v.map Cantor.integral)).map
      (coefficientMap reduce43) =
    (chart (Cantor.integralTranslated.u.map Cantor.integral)
      (Cantor.integralTranslated.v.map Cantor.integral)).map (coefficientMap reduce43)
  rw [map_chart,map_chart,A.split,translated_u,translated_v]
  simp only [Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,map_one,map_ofNat,rx,rz,map_zero,sub_zero]
  let V := A.numerator.v.map Cantor.integral
  let v := V.map reduce43
  suffices hh : v=C (3:ZMod 43)*X by
    dsimp only [v,V] at hh
    rw [hh]
    simp only [Polynomial.map_one,Polynomial.map_ofNat,map_ofNat]
  have udeg : A.numerator.u.natDegree=2 := by
    have E := congrArg natDegree A.split
    rw [natDegree_map_of_leadingCoeff_ne_zero Cantor.integral (by
      rw [A.numerator.monic.leadingCoeff,map_one]; exact one_ne_zero),
      (monic_X_sub_C _).natDegree_mul (monic_X_sub_C _),natDegree_X_sub_C,natDegree_X_sub_C] at E
    exact E
  have vdeg : v.natDegree≤1 := by
    have H := A.numerator.v_small
    rw [udeg] at H
    exact natDegree_map_le.trans (natDegree_map_le.trans (by omega))
  have eval_at (w : O) : v.eval (reduce43 w)=reduce43 (V.eval w) := by
    change (V.map reduce43).eval (reduce43 w)=_
    rw [←eval₂_eq_eval_map,eval₂_at_apply]
  have V0 : v.eval 0=0 := by simpa only [V,rz,A.branch_v,rw'] using eval_at A.z
  have V1 : v.eval 1=3 := by simpa only [V,rx,A.ordinary_v,ry] using eval_at A.x
  have shape := eq_X_add_C_of_natDegree_le_one vdeg
  rw [shape] at V0 V1 ⊢
  simp only [eval_add,eval_mul,eval_C,eval_X,mul_zero,zero_add,mul_one] at V0 V1
  rw [V0,add_zero] at V1
  rw [V0,V1,map_zero,add_zero]

#print axioms good43
#print axioms anchor_same_reduction

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre
