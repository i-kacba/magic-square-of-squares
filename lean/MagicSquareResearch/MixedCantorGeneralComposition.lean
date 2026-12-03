import MagicSquareResearch.MixedCantorGeometry
import MagicSquareResearch.MixedKummerAddition

/-! General Mumford composition, including overlapping abscissa polynomials. -/
namespace MagicSquareCenter.MixedCantorGeneral

open Polynomial MixedCantorLog MixedCantorGeometry
open MixedKummerAddition (commonFactor composed composition_factorization composed_monic)

noncomputable section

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
    mumford A*mumford B=principal (base d)*mumford ⟨a*b,w⟩ := by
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

/-- Cantor composition cancels the normalized common factor and produces an
ordinate for which the new Mumford ideal has the correct product class. -/
theorem exists_composition {A B : Chart}
    (An : A.u≠0)
    (AV : A.u∣curve-A.v^2) (BV : B.u∣curve-B.v^2) :
    ∃ w : ℚ[X], let u := composed A.u A.v B.u B.v
      u∣curve-w^2 ∧
        mumford A*mumford B=principal (base (commonFactor A.u A.v B.u B.v))*mumford ⟨u,w⟩ := by
  let d := commonFactor A.u A.v B.u B.v
  let c := gcd A.u B.u
  let g := gcd c (A.v+B.v)
  have D₁ : d∣A.u := by
    change normalize g∣A.u
    rw [normalize_dvd_iff]
    exact (gcd_dvd_left _ _).trans (gcd_dvd_left _ _)
  have D₂ : d∣B.u := by
    change normalize g∣B.u
    rw [normalize_dvd_iff]
    exact (gcd_dvd_left _ _).trans (gcd_dvd_right _ _)
  have D₃ : d∣A.v+B.v := by
    change normalize g ∣ A.v+B.v
    rw [normalize_dvd_iff]
    exact gcd_dvd_right _ _
  have dn : d≠0 := by
    intro E
    rw [E,zero_dvd_iff] at D₁
    exact An D₁
  obtain ⟨a,ha⟩ := D₁
  obtain ⟨b,hb⟩ := D₂
  obtain ⟨k,hk⟩ := D₃
  obtain ⟨q₁,hq₁⟩ := AV
  obtain ⟨q₂,hq₂⟩ := BV
  have an : a≠0 := by intro E; exact An (by simp [ha,E])
  have U : a*b=composed A.u A.v B.u B.v := by
    apply mul_left_cancel₀ (pow_ne_zero 2 dn)
    rw [←composition_factorization An,ha,hb]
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
  obtain ⟨C₁,C₂,cg⟩ := exists_gcd_eq_mul_add_mul A.u B.u
  obtain ⟨G₁,G₂,gg⟩ := exists_gcd_eq_mul_add_mul c (A.v+B.v)
  change c=A.u*C₁+B.u*C₂ at cg
  change g=c*G₁+(A.v+B.v)*G₂ at gg
  let μ : ℚ[X] := normUnit g
  let e := μ*G₁*C₁
  let f := μ*G₁*C₂
  let h := μ*G₂
  have dg : d=g*μ := normalize_apply _
  have dEF : d=e*A.u+f*B.u+h*(A.v+B.v) := by
    dsimp only [e,f,h]
    linear_combination dg+μ*gg+μ*G₁*cg
  have bez : e*a+f*b+h*k=1 := by
    apply mul_left_cancel₀ dn
    linear_combination -dEF-e*ha-f*hb-h*hk
  let w := e*a*B.v+f*b*A.v+h*l
  let r := e*(B.v-A.v)+h*q₁
  let s := f*(A.v-B.v)+h*q₂
  let j := e*q₂+f*q₁
  have rdef : w-A.v=a*r := by
    dsimp only [w,r]
    linear_combination A.v*bez+h*L₁
  have sdef : w-B.v=b*s := by
    dsimp only [w,s]
    linear_combination B.v*bez+h*L₂
  have jdef : l-k*w=a*b*j := by
    dsimp only [w,j]
    linear_combination -l*bez+e*a*L₂+f*b*L₁
  have qdef : q₁=b*j+k*r := by
    apply mul_left_cancel₀ an
    linear_combination jdef+k*rdef-L₁
  refine ⟨w, ?_, ?_⟩
  · rw [←U]
    refine ⟨d*j-r*s, ?_⟩
    calc
      _ = (curve+A.v*B.v-(A.v+B.v)*w)-(w-A.v)*(w-B.v) := by ring
      _ = _ := by rw [hl,hk,rdef,sdef]; linear_combination d*jdef
  · rw [←U]
    exact product_from_bezout ha hb hk hl hq₁ bez (show w=e*a*B.v+f*b*A.v+h*l from rfl)
      rdef sdef jdef qdef

#print axioms exists_composition

end
end MagicSquareCenter.MixedCantorGeneral
