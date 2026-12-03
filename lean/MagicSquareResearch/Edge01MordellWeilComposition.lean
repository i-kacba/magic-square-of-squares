import MagicSquareResearch.Edge01MordellWeilReduced
import MagicSquareResearch.MixedKummerAddition

/-! Explicit bounded-degree Cantor composition on the Edge01 quintic. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil

open Polynomial Edge01Abel Edge01Abel.Cantor Edge01SelmerRank
open scoped nonZeroDivisors
noncomputable section
open MagicSquareCenter.MixedKummerAddition (commonFactor composed composition_factorization composed_monic)
local notation "Y" => ordinate

private theorem Y_mul_Y : Y*Y=base curve := QuadraticAlgebra.omega_mul_omega_eq_mk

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

private theorem first_mem (a b : Affine) : a ∈ pair a b := Ideal.subset_span (by simp)

private theorem second_mem (a b : Affine) : b ∈ pair a b := Ideal.subset_span (by simp)

private theorem twice_mem {I : Ideal Affine} {x : Affine} (h : 2*x ∈ I) : x ∈ I := by
  have E : base (C (1/2))*(2:Affine)=1 := by
    calc
      _ = base (C (1/2)*C 2) := by simp only [map_mul,map_ofNat]
      _ = _ := by rw [← map_mul]; norm_num
  have H := I.mul_mem_left (base (C (1/2))) h
  rwa [←mul_assoc,E,one_mul] at H

/-- After division by the common factor, these are the four generators of
the product ideal, together with the Bézout coefficient of `Y`. -/
private theorem product_from_bezout {A B : Chart} {d a b k l w r s j q e f h : ℚ[X]}
    (ha : A.u=d*a) (hb : B.u=d*b) (hk : A.v+B.v=d*k)
    (hl : curve+A.v*B.v=d*l) (hq : curve-A.v^2=A.u*q)
    (bez : e*a+f*b+h*k=1) (hw : w=e*a*B.v+f*b*A.v+h*l)
    (rdef : w-A.v=a*r) (sdef : w-B.v=b*s)
    (jdef : l-k*w=a*b*j) (qdef : q=b*j+k*r) :
    mumford A*mumford B=principal (base d)*pair (base (a*b)) (Y-base w) := by
  let D := base d
  let U := base (a*b)
  let t := Y-base w
  let t₁ := Y-base A.v
  let t₂ := Y-base B.v
  let Z := base l-base k*Y
  let I := mumford A*mumford B
  let J : Ideal Affine := Submodule.colon I {D}
  let L : Ideal Affine := Submodule.colon J {U}
  have jmem {x : Affine} : x*D∈I → x∈J := Submodule.mem_colon_singleton.mpr
  have lmem {x : Affine} : x*U∈J → x∈L := Submodule.mem_colon_singleton.mpr
  have h1 : base A.u*base B.u=D*(D*U) := by rw [ha,hb]; simp only [D,U,map_mul]; ring
  have h2 : base A.u*t₂=D*(base a*t₂) := by rw [ha]; simp only [D,map_mul]; ring
  have h3 : t₁*base B.u=D*(base b*t₁) := by rw [hb]; simp only [D,map_mul]; ring
  have h4 : t₁*t₂=D*Z := by
    have H := congrArg base hl
    have K := congrArg base hk
    simp only [map_add,map_mul] at H K
    dsimp only [t₁,t₂,D,Z]
    calc
      _ = base curve+base A.v*base B.v-(base A.v+base B.v)*Y := by
        linear_combination Y_mul_Y
      _ = _ := by rw [H,K]; ring
  have g2 : base a*t₂=base a*t+U*base s := by
    have E := congrArg base sdef
    simp only [map_sub,map_mul] at E
    dsimp only [t₂,t,U]
    rw [map_mul]
    linear_combination base a * E
  have g3 : base b*t₁=base b*t+U*base r := by
    have E := congrArg base rdef
    simp only [map_sub,map_mul] at E
    dsimp only [t₁,t,U]
    rw [map_mul]
    linear_combination base b * E
  have g4 : Z= -(base k*t)+U*base j := by
    have E := congrArg base jdef
    simp only [map_sub,map_mul] at E
    dsimp only [Z,t,U]
    rw [map_mul]
    linear_combination E
  change I=principal D*pair U t
  apply le_antisymm
  · change pair (base A.u) t₁*pair (base B.u) t₂ ≤ _
    rw [Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    have scale {z : Affine} (hz : z∈pair U t) : D*z∈principal D*pair U t :=
      Ideal.mem_span_singleton_mul.mpr ⟨z,hz,rfl⟩
    have rest (p z : Affine) : p*t+U*z∈pair U t := by
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (second_mem U t))
        (by rw [mul_comm]; exact Ideal.mul_mem_left _ _ (first_mem U t))
    rcases hx with rfl|rfl|rfl|rfl
    · rw [h1]; exact scale (Ideal.mul_mem_left _ _ (first_mem U t))
    · rw [h2,g2]; exact scale (rest _ _)
    · rw [h3,g3]; exact scale (rest _ _)
    · rw [h4,g4,←neg_mul]; exact scale (rest _ _)
  · have H1 : D*U∈J := jmem (by
      rw [mul_comm,←h1]; exact Ideal.mul_mem_mul (first_mem (base A.u) t₁) (first_mem (base B.u) t₂))
    have H2 : base a*t₂∈J := jmem (by
      rw [mul_comm,←h2]; exact Ideal.mul_mem_mul (first_mem (base A.u) t₁) (second_mem (base B.u) t₂))
    have H3 : base b*t₁∈J := jmem (by
      rw [mul_comm,←h3]; exact Ideal.mul_mem_mul (second_mem (base A.u) t₁) (first_mem (base B.u) t₂))
    have H4 : Z∈J := jmem (by
      rw [mul_comm,←h4]; exact Ideal.mul_mem_mul (second_mem (base A.u) t₁) (second_mem (base B.u) t₂))
    have ht : t∈J := by
      have E := congrArg base bez
      have H := congrArg base hw
      simp only [map_add,map_mul,map_one] at E H
      have T : t=base e*(base a*t₂)+base f*(base b*t₁)-base h*Z := by
        dsimp only [t,t₁,t₂,Z]
        linear_combination -Y*E-H
      rw [T]
      exact J.sub_mem (J.add_mem (J.mul_mem_left _ H2) (J.mul_mem_left _ H3)) (J.mul_mem_left _ H4)
    have remove {P z : Affine} (H : P*t+U*z∈J) : z∈L := lmem (by
      have E := J.sub_mem H (J.mul_mem_left P ht)
      convert E using 1
      ring)
    have Hd : D∈L := lmem H1
    have Hr : base r∈L := remove (g3 ▸ H3)
    have Hs : base s∈L := remove (g2 ▸ H2)
    have Hj : base j∈L := remove (by simpa only [g4,←neg_mul] using H4)
    have Hv : base A.v∈L := by
      apply twice_mem
      have R := congrArg base rdef
      have S := congrArg base sdef
      have K := congrArg base hk
      simp only [map_add,map_sub,map_mul] at R S K
      have E : 2*base A.v=D*base k-base a*base r+base b*base s := by
        dsimp only [D]
        linear_combination K-R+S
      rw [E]
      exact L.add_mem (L.sub_mem (by rw [mul_comm]; exact L.mul_mem_left _ Hd)
        (L.mul_mem_left _ Hr)) (L.mul_mem_left _ Hs)
    have Hq : base q∈L := by
      rw [qdef,map_add,map_mul,map_mul]
      exact L.add_mem (L.mul_mem_left _ Hj) (L.mul_mem_left _ Hr)
    have Hu : base A.u∈L := by
      rw [ha,map_mul,mul_comm]
      exact L.mul_mem_left _ Hd
    have cg : curve=A.v*A.v+A.u*q := by linear_combination hq
    have cd : curve.derivative=(A.v.derivative+A.v.derivative)*A.v+
        A.u.derivative*q+q.derivative*A.u := by
      simp only [cg,derivative_add,derivative_mul]
      ring
    have top : L=⊤ := coprime_mem_top L
      (by
        have E := congrArg base cg
        simp only [map_add,map_mul] at E
        rw [E]
        exact L.add_mem (L.mul_mem_left _ Hv) (by rw [mul_comm]; exact L.mul_mem_left _ Hu))
      (by
        have E := congrArg base cd
        simp only [map_add,map_mul] at E
        rw [E]
        exact L.add_mem (L.add_mem (L.mul_mem_left _ Hv) (L.mul_mem_left _ Hq)) (L.mul_mem_left _ Hu))
    have one : (1:Affine)∈L := (Ideal.eq_top_iff_one L).mp top
    have hU : U∈J := by
      simpa only [L,Submodule.mem_colon_singleton,smul_eq_mul,one_mul] using one
    apply Ideal.span_singleton_mul_le_iff.mpr
    intro z hz
    have le : pair U t≤J := Ideal.span_le.mpr (by
      intro x hx
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
      rcases hx with rfl|rfl
      · exact hU
      · exact ht)
    have H := Submodule.mem_colon_singleton.mp (le hz)
    simpa only [smul_eq_mul,mul_comm] using H

def commonRaw (A B : Chart) : ℚ[X] :=
  EuclideanDomain.gcd (EuclideanDomain.gcd A.u B.u) (A.v+B.v)

theorem commonFactor_eq_normalize_raw (A B : Chart) :
    commonFactor A.u A.v B.u B.v=normalize (commonRaw A B) := by
  unfold commonFactor
  apply normalize_eq_normalize
  · have L := (gcd_dvd_left (gcd A.u B.u) (A.v+B.v)).trans (gcd_dvd_left A.u B.u)
    have R := (gcd_dvd_left (gcd A.u B.u) (A.v+B.v)).trans (gcd_dvd_right A.u B.u)
    exact EuclideanDomain.dvd_gcd (EuclideanDomain.dvd_gcd L R) (gcd_dvd_right _ _)
  · have L := (EuclideanDomain.gcd_dvd_left
      (EuclideanDomain.gcd A.u B.u) (A.v+B.v)).trans (EuclideanDomain.gcd_dvd_left A.u B.u)
    have R := (EuclideanDomain.gcd_dvd_left
      (EuclideanDomain.gcd A.u B.u) (A.v+B.v)).trans (EuclideanDomain.gcd_dvd_right A.u B.u)
    exact dvd_gcd (dvd_gcd L R) (EuclideanDomain.gcd_dvd_right _ _)

def sumOrdinate (A B : Chart) : ℚ[X] :=
  let c := EuclideanDomain.gcd A.u B.u
  let d := commonFactor A.u A.v B.u B.v
  let μ := C (commonRaw A B).leadingCoeff⁻¹
  let k := μ*EuclideanDomain.gcdA c (A.v+B.v)
  let e := k*EuclideanDomain.gcdA A.u B.u
  let f := k*EuclideanDomain.gcdB A.u B.u
  let h := μ*EuclideanDomain.gcdB c (A.v+B.v)
  e*(A.u/d)*B.v+f*(B.u/d)*A.v+h*((curve+A.v*B.v)/d)

private theorem composed_data (A B : Chart) :
    let u := composed A.u A.v B.u B.v
    let W := sumOrdinate A B
    u∣curve-W^2 ∧ mumford A*mumford B=
      principal (base (commonFactor A.u A.v B.u B.v))*pair (base u) (Y-base W) := by
  let c := EuclideanDomain.gcd A.u B.u
  let g := commonRaw A B
  let d := commonFactor A.u A.v B.u B.v
  let μ := C g.leadingCoeff⁻¹
  let k := μ*EuclideanDomain.gcdA c (A.v+B.v)
  let e := k*EuclideanDomain.gcdA A.u B.u
  let f := k*EuclideanDomain.gcdB A.u B.u
  let h := μ*EuclideanDomain.gcdB c (A.v+B.v)
  let W := sumOrdinate A B
  let u := composed A.u A.v B.u B.v
  have gd : g∣A.u := (EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_left _ _)
  have gn : g≠0 := by intro z; exact A.monic.ne_zero (zero_dvd_iff.mp (z ▸ gd))
  have dg : d=normalize g := commonFactor_eq_normalize_raw A B
  have dn : d≠0 := by rw [dg]; exact fun z => gn (normalize_eq_zero.mp z)
  have dal : d∣A.u := dg.symm ▸ normalize_dvd_iff.mpr gd
  have dbr : d∣B.u := dg.symm ▸ normalize_dvd_iff.mpr
    ((EuclideanDomain.gcd_dvd_left _ _).trans (EuclideanDomain.gcd_dvd_right _ _))
  have dv : d∣A.v+B.v := dg.symm ▸ normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right _ _)
  have dN : d∣curve+A.v*B.v := by
    have H := dvd_add (dal.trans A.valid) (dv.mul_left A.v)
    convert H using 1
    ring
  have hd : d=e*A.u+f*B.u+h*(A.v+B.v) := by
    have cg := EuclideanDomain.gcd_eq_gcd_ab A.u B.u
    have gg := EuclideanDomain.gcd_eq_gcd_ab c (A.v+B.v)
    change c=_ at cg
    change g=_ at gg
    have eq : d=g*μ := by rw [dg,normalize_apply,coe_normUnit_of_ne_zero gn]
    dsimp only [e,f,h,k]
    linear_combination eq+μ*gg+μ*EuclideanDomain.gcdA c (A.v+B.v)*cg
  have hy : d*W=e*A.u*B.v+f*B.u*A.v+h*(curve+A.v*B.v) := by
    change d*(e*(A.u/d)*B.v+f*(B.u/d)*A.v+h*((curve+A.v*B.v)/d))=_
    rw [show d*(e*(A.u/d)*B.v+f*(B.u/d)*A.v+h*((curve+A.v*B.v)/d))=
        e*(d*(A.u/d))*B.v+f*(d*(B.u/d))*A.v+h*(d*((curve+A.v*B.v)/d)) by ring,
      EuclideanDomain.mul_div_cancel' dn dal,EuclideanDomain.mul_div_cancel' dn dbr,
      EuclideanDomain.mul_div_cancel' dn dN]
  obtain ⟨a,ha⟩ := dal
  obtain ⟨b,hb⟩ := dbr
  obtain ⟨k,hk⟩ := dv
  obtain ⟨q₁,hq₁⟩ := A.valid
  obtain ⟨q₂,hq₂⟩ := B.valid
  have an : a≠0 := by intro E; exact A.monic.ne_zero (by simp [ha,E])
  have U : a*b=composed A.u A.v B.u B.v := by
    apply mul_left_cancel₀ (pow_ne_zero 2 dn)
    rw [←composition_factorization A.monic.ne_zero,ha,hb]
    ring
  let l := a*q₁+A.v*k
  have hl : curve+A.v*B.v=d*l := by
    dsimp only [l]
    rw [ha] at hq₁
    linear_combination hq₁+A.v*hk
  have L₁ : l-k*A.v=a*q₁ := by dsimp only [l]; ring
  have L₂ : l-k*B.v=b*q₂ := by
    apply mul_left_cancel₀ dn
    rw [hb] at hq₂
    linear_combination -hl+B.v*hk+hq₂
  have bez : e*a+f*b+h*k=1 := by
    apply mul_left_cancel₀ dn
    linear_combination -hd-e*ha-f*hb-h*hk
  have hw : W=e*a*B.v+f*b*A.v+h*l := by
    apply mul_left_cancel₀ dn
    linear_combination hy+e*B.v*ha+f*A.v*hb+h*hl
  let r := e*(B.v-A.v)+h*q₁
  let s := f*(A.v-B.v)+h*q₂
  let j := e*q₂+f*q₁
  have rdef : W-A.v=a*r := by
    rw [hw]
    dsimp only [r]
    linear_combination A.v*bez+h*L₁
  have sdef : W-B.v=b*s := by
    rw [hw]
    dsimp only [s]
    linear_combination B.v*bez+h*L₂
  have jdef : l-k*W=a*b*j := by
    rw [hw]
    dsimp only [j]
    linear_combination -l*bez+e*a*L₂+f*b*L₁
  have qdef : q₁=b*j+k*r := by
    apply mul_left_cancel₀ an
    linear_combination jdef+k*rdef-L₁
  change composed A.u A.v B.u B.v∣curve-W^2 ∧ _
  constructor
  · rw [←U]
    refine ⟨d*j-r*s, ?_⟩
    calc
      _ = (curve+A.v*B.v-(A.v+B.v)*W)-(W-A.v)*(W-B.v) := by ring
      _ = _ := by rw [hl,hk,rdef,sdef]; linear_combination d*jdef
  · change mumford A*mumford B=principal (base d)*pair (base (composed A.u A.v B.u B.v)) (Y-base W)
    rw [←U]
    exact product_from_bezout ha hb hk hl hq₁ bez hw
      rdef sdef jdef qdef

def composedChart (A B : Chart) : Chart :=
  reduceOrdinate ⟨_,sumOrdinate A B,composed_monic A.monic B.monic,(composed_data A B).1⟩

theorem composed_class (A B : Chart) : chartClass (composedChart A B)=chartClass A+chartClass B := by
  let d := commonFactor A.u A.v B.u B.v
  have dn : d≠0 := by
    intro eq
    have H := composition_factorization (u₂:=B.u) (v₂:=B.v) (v₁:=A.v) A.monic.ne_zero
    change A.u*B.u=d^2*_ at H
    exact (mul_ne_zero A.monic.ne_zero B.monic.ne_zero) (by simpa [eq] using H)
  unfold composedChart
  rw [reduceOrdinate_class]
  let O : Chart := ⟨_,sumOrdinate A B,composed_monic A.monic B.monic,(composed_data A B).1⟩
  have hab : ((chartIdeal A*chartIdeal B : IdealUnit) : FractionalIdeal Affine⁰ FunctionField)=
      (mumford A*mumford B : Ideal Affine) := by rw [Units.val_mul,chart_value,chart_value,FractionalIdeal.coeIdeal_mul]
  change ClassGroup.mk FunctionField (chartIdeal O)=ClassGroup.mk FunctionField (chartIdeal A)*ClassGroup.mk FunctionField (chartIdeal B)
  rw [←map_mul]
  exact (ClassGroup.mk_eq_mk_of_coe_ideal (chart_value O) hab).mpr
    ⟨base d,1,base_ne_zero dn,one_ne_zero,by
      rw [Ideal.span_singleton_one,Ideal.top_mul]
      exact (composed_data A B).2.symm⟩

#print axioms composed_class
end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil
