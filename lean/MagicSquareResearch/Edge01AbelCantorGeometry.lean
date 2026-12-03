import MagicSquareResearch.Edge01AbelAffine
import MagicSquareResearch.Edge01AbelResidue
import Mathlib.RingTheory.Ideal.Colon

/-! Exact ideal arithmetic for Cantor charts on model 01. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor

open Edge01Abel Edge01SquareDisk Polynomial
open scoped nonZeroDivisors
noncomputable section

abbrev curve : ℚ[X] := curvePolynomial ℚ
local notation "Y" => ordinate

structure Chart where
  u : ℚ[X]
  v : ℚ[X]
  monic : u.Monic
  valid : u ∣ curve-v^2

private theorem Y_sub_mul_add (w : ℚ[X]) :
    (Y-base w)*(Y+base w) = base (curve-w^2) := by
  calc
    _ = Y*Y-(base w)^2 := by ring
    _ = _ := by
      rw [show Y*Y=base curve from QuadraticAlgebra.omega_mul_omega_eq_mk, map_sub, map_pow]

private theorem curve_smooth : IsCoprime curve curve.derivative := by
  let scale : ℚ[X] := C (4620:ℚ)*X
  have E : (monicModel ℚ).comp scale=C ((4620:ℚ)^4)*curve := by
    apply Polynomial.funext
    intro x
    simp only [eval_comp,scale,eval_mul,eval_C,eval_X]
    exact scaled_model x
  have D := congrArg derivative E
  have D' : (monicModel ℚ).derivative.comp scale*C (4620:ℚ)=C ((4620:ℚ)^4)*curve.derivative := by
    simpa only [derivative_comp,scale,derivative_C_mul_X,derivative_mul,derivative_C,
      derivative_X,zero_mul,mul_zero,zero_add,add_zero,one_mul,mul_one,
      mul_comm (C (4620:ℚ))] using D
  have cop := (monicModel_smooth ℚ).map (compRingHom scale)
  change IsCoprime ((monicModel ℚ).comp scale) ((monicModel ℚ).derivative.comp scale) at cop
  have cUnit : IsUnit (C (4620:ℚ)) := (isUnit_iff_ne_zero.mpr (by norm_num : (4620:ℚ)≠0)).map C
  obtain ⟨u,eu⟩ := cUnit
  have Ccop : IsCoprime ((monicModel ℚ).comp scale) (C (4620:ℚ)) := by
    refine ⟨0,↑u⁻¹,?_⟩
    rw [←eu,zero_mul,zero_add,Units.inv_mul]
  have H := cop.mul_right Ccop
  rw [E,D'] at H
  exact H.of_mul_left_right.of_mul_right_right

private theorem coprime_mem_top (I : Ideal Affine) (h : base curve∈I) (hd : base curve.derivative∈I) : I=⊤ := by
  obtain ⟨a,b,e⟩ := curve_smooth
  have E := congrArg base e
  rw [map_add, map_mul, map_mul, map_one] at E
  exact (Ideal.eq_top_iff_one I).mpr (E ▸ I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ hd))

abbrev principal (a : Affine) : Ideal Affine := Ideal.span {a}
abbrev pair (a b : Affine) : Ideal Affine := Ideal.span {a,b}

private theorem first_mem (a b : Affine) : a∈pair a b := Ideal.subset_span (by simp)
private theorem second_mem (a b : Affine) : b∈pair a b := Ideal.subset_span (by simp)

private theorem pair_eq_sup (a b : Affine) : pair a b = principal a ⊔ principal b := by
  rw [← Ideal.span_union, Set.singleton_union]

private theorem pair_shift {a b k : Affine} : pair a (b+a*k) = pair a b := by
  exact Ideal.span_pair_add_left_mul (x := a) (y := b) (z := k)

/-- The two generators of a Mumford ideal are unchanged by replacing its
ordinate polynomial by a congruent one. -/
def mumford (A : Chart) : Ideal Affine := pair (base A.u) (Y-base A.v)

theorem mumford_congr {A : Chart} {w : ℚ[X]} (h : A.u∣w-A.v) :
    mumford A = pair (base A.u) (Y-base w) := by
  obtain ⟨q,hq⟩ := h
  have E := congrArg base hq
  rw [map_sub,map_mul] at E
  have e : Y-base w = (Y-base A.v)+base A.u*(-base q) := by
    linear_combination -E
  rw [e,pair_shift]
  rfl

def conjugate (A : Chart) : Chart := ⟨A.u,-A.v,A.monic,by simpa only [neg_sq] using A.valid⟩

private theorem half_two : base (C (1/2))*(2:Affine)=1 := by
  calc
    _ = base (C (1/2)*C 2) := by simp only [map_mul,map_ofNat]
    _ = _ := by rw [← map_mul]; norm_num

/-- A valid Mumford ideal times its conjugate is the principal ideal of u. -/
theorem mumford_mul_conjugate {A : Chart} (h : A.u∣curve-A.v^2) :
    mumford A * mumford (conjugate A) = principal (base A.u) := by
  obtain ⟨q,hq⟩ := h
  let a := base A.u
  let tm := Y-base A.v
  let tp := Y+base A.v
  have hn : tm*tp=a*base q := by
    change (Y-base A.v)*(Y+base A.v)=_
    rw [Y_sub_mul_add,hq,map_mul]
  have rewrite : mumford A * mumford (conjugate A) = pair a tm * pair a tp := by
    simp only [mumford,conjugate,map_neg,sub_neg_eq_add,a,tm,tp]
  rw [rewrite]
  apply le_antisymm
  · rw [Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    · exact Ideal.mem_span_singleton.mpr ⟨_,hn⟩
  · let I := pair a tm * pair a tp
    let J : Ideal Affine := Submodule.colon I {a}
    have push {z : Affine} : z*a∈I → z∈J := Submodule.mem_colon_singleton.mpr
    have hu : a∈J := push (Ideal.mul_mem_mul (first_mem a tm) (first_mem a tp))
    have ht : tm∈J := push (Ideal.mul_mem_mul (second_mem a tm) (first_mem a tp))
    have hs : tp∈J := push (by
      rw [mul_comm tp a]
      exact Ideal.mul_mem_mul (first_mem a tm) (second_mem a tp))
    have hqJ : base q∈J := push (by
      rw [mul_comm,←hn]
      exact Ideal.mul_mem_mul (second_mem a tm) (second_mem a tp))
    have twice : 2*base A.v∈J := by
      convert J.sub_mem hs ht using 1
      dsimp [tm,tp]
      ring
    have hv : base A.v∈J := by
      have m := J.mul_mem_left (base (C (1/2))) twice
      rw [←mul_assoc,half_two,one_mul] at m
      exact m
    have ge : curve=A.v*A.v+q*A.u := by linear_combination hq
    have gd : curve.derivative=(A.v.derivative+A.v.derivative)*A.v+
        q.derivative*A.u+A.u.derivative*q := by
      simp only [ge,derivative_add,derivative_mul]
      ring
    have htop : J=⊤ := coprime_mem_top J
      (by
        simp only [ge,map_add,map_mul]
        exact J.add_mem (J.mul_mem_left _ hv) (J.mul_mem_left _ hu))
      (by
        simp only [gd,map_add,map_mul]
        exact J.add_mem (J.add_mem (J.mul_mem_left _ hv) (J.mul_mem_left _ hu)) (J.mul_mem_left _ hqJ))
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have one : (1:Affine)∈J := (Ideal.eq_top_iff_one J).mp htop
    simpa only [J,Submodule.mem_colon_singleton,smul_eq_mul,one_mul] using one

/-- The principal ideal of Y-W factors into three ideals with common
ordinate W. Repetition of an abscissa factor is allowed. -/
theorem interpolation_ideal {u v z w : ℚ[X]} {c : ℚ} (hc : c≠0)
    (h : curve-w^2=C c*(u*v)*z) :
    pair (base u) (Y-base w)*pair (base v) (Y-base w)*pair (base z) (Y-base w)=
      principal (Y-base w) := by
  let a := base u
  let b := base v
  let d := base z
  let t := Y-base w
  have fac : t*(Y+base w)=base (C c)*(a*b)*d := by
    change (Y-base w)*(Y+base w)=_
    rw [Y_sub_mul_add,h]
    simp only [map_mul,a,b,d]
  have cInv : base (C c⁻¹)*base (C c)=1 := by
    rw [←map_mul,←map_mul, inv_mul_cancel₀ hc,map_one,map_one]
  have abd : t∣a*b*d := by
    refine ⟨base (C c⁻¹)*(Y+base w),?_⟩
    calc
      _ = base (C c⁻¹)*(base (C c)*(a*b)*d) := by
        rw [show base (C c⁻¹)*(base (C c)*(a*b)*d)=(base (C c⁻¹)*base (C c))*(a*b*d) by ring,
          cInv,one_mul]
      _ = _ := by rw [←fac]; ring
  change pair a t*pair b t*pair d t=principal t
  apply le_antisymm
  · simp only [pair_eq_sup,Ideal.sup_mul,Ideal.mul_sup,Ideal.span_singleton_mul_span_singleton,
      sup_le_iff,Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton]
    exact ⟨⟨⟨abd,⟨b*d,by ring⟩⟩,⟨⟨a*d,by ring⟩,⟨t*d,by ring⟩⟩⟩,
      ⟨⟨⟨a*b,by ring⟩,⟨b*t,by ring⟩⟩,⟨⟨a*t,by ring⟩,⟨t*t,by ring⟩⟩⟩⟩
  · let I := pair a t*pair b t*pair d t
    let J : Ideal Affine := Submodule.colon I {t}
    have push {x : Affine} : x*t∈I → x∈J := Submodule.mem_colon_singleton.mpr
    have prod {x y k : Affine} (hx : x∈pair a t) (hy : y∈pair b t) (hk : k∈pair d t) :
        x*y*k∈I := Ideal.mul_mem_mul (Ideal.mul_mem_mul hx hy) hk
    have hab : a*b∈J := push (prod (first_mem a t) (first_mem b t) (second_mem d t))
    have had : a*d∈J := push (by
      rw [mul_right_comm]; exact prod (first_mem a t) (second_mem b t) (first_mem d t))
    have hbd : b*d∈J := push (by
      rw [mul_comm,←mul_assoc]; exact prod (second_mem a t) (first_mem b t) (first_mem d t))
    have ht : t∈J.radical := Ideal.mem_radical_iff.mpr ⟨2,push (by
      rw [pow_two]; exact prod (second_mem a t) (second_mem b t) (second_mem d t))⟩
    have plus : Y+base w∈J := push (by
      rw [mul_comm,fac]
      simpa only [mul_assoc] using I.mul_mem_left (base (C c))
        (prod (first_mem a t) (first_mem b t) (first_mem d t)))
    have twice : 2*base w∈J.radical := by
      convert J.radical.sub_mem (Ideal.le_radical plus) ht using 1
      dsimp [t]
      ring
    have hw : base w∈J.radical := by
      have m := J.radical.mul_mem_left (base (C (1/2))) twice
      rw [←mul_assoc,half_two,one_mul] at m
      exact m
    have ge : curve=w*w+(C c*u)*(v*z) := by linear_combination h
    have gd : curve.derivative=(w.derivative+w.derivative)*w+
        C c*(u.derivative*(v*z)+v.derivative*(u*z)+z.derivative*(u*v)) := by
      simp only [ge,derivative_add,derivative_mul,derivative_C,zero_mul,zero_add]
      ring
    have htop : J.radical=⊤ := coprime_mem_top J.radical
      (by
        simp only [ge,map_add,map_mul]
        exact J.radical.add_mem (J.radical.mul_mem_left _ hw) (J.radical.mul_mem_left _ (Ideal.le_radical hbd)))
      (by
        simp only [gd,map_add,map_mul]
        exact J.radical.add_mem (J.radical.mul_mem_left _ hw)
          (J.radical.mul_mem_left _ (J.radical.add_mem
            (J.radical.add_mem (J.radical.mul_mem_left _ (Ideal.le_radical hbd))
              (J.radical.mul_mem_left _ (Ideal.le_radical had)))
            (J.radical.mul_mem_left _ (Ideal.le_radical hab)))))
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    have one : (1:Affine)∈J := (Ideal.eq_top_iff_one J).mp (Ideal.radical_eq_top.mp htop)
    simpa only [J,Submodule.mem_colon_singleton,smul_eq_mul,one_mul] using one


private abbrev FI := FractionalIdeal Affine⁰ FunctionField

private theorem nonzero_base {u : ℚ[X]} (h : u≠0) : base u≠0 := by
  intro z
  exact h (QuadraticAlgebra.algebraMap_injective (z.trans (map_zero base).symm))

private theorem nonzero_sub (w : ℚ[X]) : Y-base w≠0 := by
  intro z
  have h := congrArg QuadraticAlgebra.im z
  change (1-0:ℚ[X])=0 at h
  simp at h

private theorem principal_unit {z : Affine} (h : z≠0) :
    IsUnit ((principal z : Ideal Affine):FI) := by
  let f : FunctionFieldˣ := Units.mk0 (algebraMap Affine FunctionField z)
    (by simpa only [map_zero] using (IsFractionRing.injective Affine FunctionField).ne h)
  refine ⟨toPrincipalIdeal Affine FunctionField f,?_⟩
  rw [coe_toPrincipalIdeal]
  exact (FractionalIdeal.coeIdeal_span_singleton z).symm

def chartIdeal (A : Chart) : IdealUnit :=
  (show IsUnit (mumford A : FI) from by
    apply isUnit_of_mul_isUnit_left (y := (mumford (conjugate A) : FI))
    rw [←FractionalIdeal.coeIdeal_mul,mumford_mul_conjugate A.valid]
    exact principal_unit (nonzero_base A.monic.ne_zero)).unit

theorem chart_value (A : Chart) : (chartIdeal A : FI)=mumford A := IsUnit.unit_spec _

def chartClass (A : Chart) : DivisorClass := Additive.ofMul (ClassGroup.mk FunctionField (chartIdeal A))

private theorem class_principal {I : IdealUnit} {z : Affine} (h : z≠0)
    (e : (I:FI)=(principal z : FI)) : ClassGroup.mk FunctionField I=1 :=
  (ClassGroup.mk_eq_one_of_coe_ideal e).mpr ⟨z,h,rfl⟩

theorem class_conjugate (A : Chart) : chartClass A+chartClass (conjugate A)=0 := by
  change ClassGroup.mk FunctionField (chartIdeal A)*ClassGroup.mk FunctionField (chartIdeal (conjugate A))=1
  rw [←map_mul]
  apply class_principal (nonzero_base A.monic.ne_zero)
  rw [Units.val_mul,chart_value,chart_value,←FractionalIdeal.coeIdeal_mul,mumford_mul_conjugate A.valid]

/-- The factorization and ordinate congruences are exact rational
polynomial identities. The output ideal represents the sum. -/
theorem reduced_class (A B out : Chart) {w : ℚ[X]} {c : ℚ} (cn : c≠0)
    (factored : curve-w^2=C c*(A.u*B.u)*out.u)
    (ha : A.u∣w-A.v) (hb : B.u∣w-B.v) (ho : out.u∣w+out.v) :
    chartClass out=chartClass A+chartClass B := by
  have h : chartClass A+chartClass B+chartClass (conjugate out)=0 := by
    change ClassGroup.mk FunctionField (chartIdeal A)*ClassGroup.mk FunctionField (chartIdeal B)*
      ClassGroup.mk FunctionField (chartIdeal (conjugate out))=1
    rw [←map_mul,←map_mul]
    apply class_principal (nonzero_sub w)
    have hC : (conjugate out).u∣w-(conjugate out).v := by
      simpa only [conjugate,sub_neg_eq_add] using ho
    rw [Units.val_mul,Units.val_mul,chart_value,chart_value,chart_value,
      ←FractionalIdeal.coeIdeal_mul,←FractionalIdeal.coeIdeal_mul,
      mumford_congr ha,mumford_congr hb,mumford_congr hC]
    simpa only [conjugate] using congrArg (fun I : Ideal Affine => (I:FI))
      (interpolation_ideal cn factored)
  exact add_right_cancel ((class_conjugate out).trans h.symm)


private theorem unreduced_ideal {u v w : ℚ[X]} (f : u*v ∣ curve-w^2) :
    pair (base u) (Y-base w)*pair (base v) (Y-base w) =
      pair (base (u*v)) (Y-base w) := by
  obtain ⟨q,h⟩ := f
  let a := base u
  let b := base v
  let t := Y-base w
  have fac : t*(Y+base w)=a*b*base q := by
    change (Y-base w)*(Y+base w)=_
    rw [Y_sub_mul_add,h,map_mul,map_mul]
  change pair a t*pair b t=pair (base (u*v)) t
  rw [map_mul]
  apply le_antisymm
  · rw [Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact first_mem _ _
    · exact (pair (a*b) t).mul_mem_left _ (second_mem _ _)
    · rw [mul_comm t b]
      exact (pair (a*b) t).mul_mem_left b (second_mem _ _)
    · exact (pair (a*b) t).mul_mem_left _ (second_mem _ _)
  · let I := pair a t*pair b t
    let J : Ideal Affine := Submodule.colon I {t}
    have ab : a*b∈I := Ideal.mul_mem_mul (first_mem a t) (first_mem b t)
    have push {z : Affine} : z*t∈I → z∈J := Submodule.mem_colon_singleton.mpr
    have ja : a∈J := push (Ideal.mul_mem_mul (first_mem a t) (second_mem b t))
    have jb : b∈J := push (by rw [mul_comm]; exact Ideal.mul_mem_mul (second_mem a t) (first_mem b t))
    have jt : t∈J := push (Ideal.mul_mem_mul (second_mem a t) (second_mem b t))
    have plus : Y+base w∈J := push (by rw [mul_comm,fac,mul_comm]; exact I.mul_mem_left _ ab)
    have tw : (2:Affine)*base w=Y+base w-t := by dsimp [t]; ring
    have Ur : IsUnit (2:Affine) := by
      simpa only [RingHom.comp_apply,map_ofNat] using
        (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ)≠0)).map (base.comp C)
    have jw : base w∈J := (J.unit_mul_mem_iff_mem Ur).mp (by rw [tw]; exact J.sub_mem plus jt)
    have jm {p q : Affine} (h : p∈J) : p*q∈J := by simpa only [mul_comm] using J.mul_mem_left q h
    have ge : curve=w*w+(u*v)*q := by linear_combination h
    have de : curve.derivative=(w.derivative+w.derivative)*w+
        (u.derivative*v+v.derivative*u)*q+(u*v)*q.derivative := by
      simp only [ge,derivative_add,derivative_mul]
      ring
    have hF : base curve∈J := by
      simp only [ge,map_add,map_mul]
      exact J.add_mem (J.mul_mem_left _ jw) (jm (J.mul_mem_left _ jb))
    have hD : base curve.derivative∈J := by
      simp only [de,map_add,map_mul]
      exact J.add_mem (J.add_mem (J.mul_mem_left _ jw)
        (jm (J.add_mem (J.mul_mem_left _ jb) (J.mul_mem_left _ ja))))
        (jm (J.mul_mem_left _ jb))
    have top := coprime_mem_top J hF hD
    have one : (1:Affine)∈J := (Ideal.eq_top_iff_one J).mp top
    have tm : t∈ I := by
      simpa only [J,Submodule.mem_colon_singleton,smul_eq_mul,one_mul] using one
    exact Ideal.span_le.mpr (by
      intro z hz
      rcases (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hz :
          z=a*b ∨ z=t) with rfl|rfl
      · exact ab
      · exact tm)

/-- The initial secant and tangent need no reduction step when the
interpolating ordinate already lies over a quadratic abscissa. -/
theorem unreduced_class (A B out : Chart) (p : out.u=A.u*B.u)
    (ha : A.u∣out.v-A.v) (hb : B.u∣out.v-B.v) :
    chartClass out=chartClass A+chartClass B := by
  have E : chartIdeal out=chartIdeal A*chartIdeal B := by
    apply Units.ext
    rw [Units.val_mul,chart_value,chart_value,chart_value,←FractionalIdeal.coeIdeal_mul]
    rw [mumford_congr ha,mumford_congr hb]
    have div : A.u*B.u ∣ curve-out.v^2 := p ▸ out.valid
    have EQ := unreduced_ideal div
    change (pair (base out.u) (Y-base out.v) : FI) = _
    rw [p,EQ]
  change Additive.ofMul (ClassGroup.mk FunctionField (chartIdeal out)) = _
  rw [E,map_mul]
  rfl

#print axioms unreduced_class
#print axioms chart_value
#print axioms reduced_class

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor

