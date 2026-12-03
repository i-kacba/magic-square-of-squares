import MagicSquareResearch.Edge01AbelAffine

/-! Denominator support for the actual principal function. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open scoped nonZeroDivisors
noncomputable section

private theorem split_power {G : Type*} [CommGroup G] (x y : G) (n : ℤ) :
    (x/y)^n = (x^n.toNat*y^(-n).toNat)/(y^n.toNat*x^(-n).toNat) := by
  have E : n = (n.toNat : ℤ)-((-n).toNat : ℤ) := by omega
  calc
    (x/y)^n = (x/y)^((n.toNat : ℤ)-((-n).toNat : ℤ)) := congrArg (fun k : ℤ => (x/y)^k) E
    _ = _ := by
      rw [zpow_sub,zpow_natCast,zpow_natCast,←div_eq_mul_inv,div_pow,div_pow,
        div_div_eq_mul_div,div_mul_eq_mul_div,div_div]

private theorem clear_signed {G : Type*} [CommGroup G] (A D P C f : G) (m k : ℤ)
    (h : (A/D)^k*f=(P/C)^m) :
    f*((A^k.toNat*D^(-k).toNat)*(C^m.toNat*P^(-m).toNat)) =
      (D^k.toNat*A^(-k).toNat)*(P^m.toNat*C^(-m).toNat) := by
  rw [split_power A D k,split_power P C m] at h
  let a := A^k.toNat*D^(-k).toNat
  let b := D^k.toNat*A^(-k).toNat
  let c := P^m.toNat*C^(-m).toNat
  let d := C^m.toNat*P^(-m).toNat
  change (a/b)*f=c/d at h
  change f*(a*d)=b*c
  calc
    _ = ((a/b)*f)*(b*d) := by
      calc
        _ = ((a/b)*b)*f*d := by rw [div_mul_cancel]; ac_rfl
        _ = _ := by ac_rfl
    _ = (c/d)*(b*d) := by rw [h]
    _ = ((c/d)*d)*b := by ac_rfl
    _ = _ := by rw [div_mul_cancel,mul_comm]

/-- The same function from the principal relation has no affine poles
after inverting any common element of the four integral ideals. -/
theorem principal_power_denominator {R : Type*} [CommRing R] [IsDomain R]
    {A D P C : (FractionalIdeal R⁰ (FractionRing R))ˣ}
    {a d p c : Ideal R} (ha : (A:FractionalIdeal R⁰ (FractionRing R))=a)
    (hd : (D:FractionalIdeal R⁰ (FractionRing R))=d)
    (hp : (P:FractionalIdeal R⁰ (FractionRing R))=p)
    (hc : (C:FractionalIdeal R⁰ (FractionRing R))=c)
    {z : R} (nz : z≠0) (za : z∈a) (zd : z∈d) (zp : z∈p) (zc : z∈c)
    {m k : ℤ} {f : (FractionRing R)ˣ}
    (rel : (A/D)^k*toPrincipalIdeal R (FractionRing R) f=(P/C)^m) :
    ∃ b : R, (f:FractionRing R)=algebraMap R (FractionRing R) b /
      algebraMap R (FractionRing R) (z^(k.toNat+(-k).toNat+(m.toNat+(-m).toNat))) := by
  let N := k.toNat+(-k).toNat+(m.toNat+(-m).toNat)
  let L : Ideal R := (a^k.toNat*d^(-k).toNat)*(c^m.toNat*p^(-m).toNat)
  let I : Ideal R := (d^k.toNat*a^(-k).toNat)*(p^m.toNat*c^(-m).toNat)
  have E : FractionalIdeal.spanSingleton R⁰ (f : FractionRing R) *
      (L : FractionalIdeal R⁰ (FractionRing R)) = (I : FractionalIdeal R⁰ (FractionRing R)) := by
    have H := congrArg (fun u : (FractionalIdeal R⁰ (FractionRing R))ˣ =>
      (u : FractionalIdeal R⁰ (FractionRing R))) (clear_signed A D P C _ m k rel)
    simpa only [Units.val_mul,Units.val_pow_eq_pow_val,coe_toPrincipalIdeal,ha,hd,hp,hc,
      FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_pow,L,I] using H
  have mem : z^N∈L := by
    dsimp only [N,L]
    rw [pow_add,pow_add _ k.toNat,pow_add _ m.toNat]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.pow_mem_pow za _) (Ideal.pow_mem_pow zd _))
      (Ideal.mul_mem_mul (Ideal.pow_mem_pow zc _) (Ideal.pow_mem_pow zp _))
  let j := algebraMap R (FractionRing R)
  have M : (f:FractionRing R)*j (z^N) ∈ (I:FractionalIdeal R⁰ (FractionRing R)) := by
    rw [←E]
    exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self R⁰ _)
      (FractionalIdeal.mem_coeIdeal_of_mem R⁰ mem)
  obtain ⟨b,_,h⟩ := (FractionalIdeal.mem_coeIdeal R⁰).mp M
  refine ⟨b,(eq_div_iff ?_).mpr h.symm⟩
  simpa only [map_zero] using (IsFractionRing.injective R (FractionRing R)).ne (pow_ne_zero N nz)

open Polynomial

def anchorSupport (a b : ℚ[X]) (x : ℚ) : ℚ[X] :=
  a*b*(X-C x)*(X-C 1)

private theorem ordinary_support (a b : ℚ[X]) (x y z : ℚ)
    (h : z=x ∨ z=1) : base (anchorSupport a b x) ∈ pointIdeal z y := by
  have div : X-C z ∣ anchorSupport a b x := by
    rcases h with rfl|rfl
    · exact ⟨a*b*(X-C 1),by unfold anchorSupport; ring⟩
    · exact ⟨a*b*(X-C x),by unfold anchorSupport; ring⟩
  obtain ⟨q,hq⟩ := div
  rw [hq,map_mul,mul_comm]
  exact (pointIdeal z y).mul_mem_left _ (Ideal.subset_span (by simp [pointIdeal]))

/-- For the 01 principal relation the moving point and its center contribute
only the factors X-x and X-1 to the support of the same principal function. -/
theorem ordinary_principal_denominator {a b : ℚ[X]} (am : a.Monic) (bm : b.Monic)
    {I J : Ideal Affine} {U V : IdealUnit}
    (iu : (U:FractionalIdeal Affine⁰ FunctionField)=I)
    (jv : (V:FractionalIdeal Affine⁰ FunctionField)=J)
    (Ia : base a∈I) (Jb : base b∈J)
    {x y : ℚ} (h : y^2=(Edge01SquareDisk.curvePolynomial ℚ).eval x) (yn : y≠0)
    (center : (3:ℚ)^2=(Edge01SquareDisk.curvePolynomial ℚ).eval 1)
    {m k : ℤ} {f : FunctionFieldˣ}
    (rel : (U/V)^k*toPrincipalIdeal Affine FunctionField f=
      (ordinaryIdeal h yn/ordinaryIdeal center (by norm_num))^m) :
    ∃ z : Affine, (f:FunctionField)=algebraMap Affine FunctionField z /
      algebraMap Affine FunctionField ((base (anchorSupport a b x))^
        (k.toNat+(-k).toNat+(m.toNat+(-m).toNat))) := by
  have Sa : base (anchorSupport a b x)∈I := by
    rw [show anchorSupport a b x=a*(b*(X-C x)*(X-C 1)) by unfold anchorSupport; ring,map_mul,mul_comm]
    exact I.mul_mem_left _ Ia
  have Sb : base (anchorSupport a b x)∈J := by
    rw [show anchorSupport a b x=b*(a*(X-C x)*(X-C 1)) by unfold anchorSupport; ring,map_mul,mul_comm]
    exact J.mul_mem_left _ Jb
  have S := (((am.mul bm).mul (monic_X_sub_C x)).mul (monic_X_sub_C 1)).ne_zero
  have sn : base (anchorSupport a b x)≠0 := by
    intro z
    apply S
    exact QuadraticAlgebra.algebraMap_injective (z.trans (map_zero base).symm)
  exact principal_power_denominator iu jv (ordinaryIdeal_value h yn)
    (ordinaryIdeal_value center (by norm_num)) sn Sa Sb
    (ordinary_support a b x y x (Or.inl rfl)) (ordinary_support a b x 3 1 (Or.inr rfl)) rel

#print axioms principal_power_denominator
#print axioms ordinary_principal_denominator

/-- Clear an actual field representative of the same principal function.
The resulting equality consists only of integral ideals and can be
extended along the disk restriction maps. -/
theorem clear_principal_relation {R : Type*} [CommRing R] [IsDomain R]
    {A D P C : (FractionalIdeal R⁰ (FractionRing R))ˣ}
    {a d p c : Ideal R} (ha : (A:FractionalIdeal R⁰ (FractionRing R))=a)
    (hd : (D:FractionalIdeal R⁰ (FractionRing R))=d)
    (hp : (P:FractionalIdeal R⁰ (FractionRing R))=p)
    (hc : (C:FractionalIdeal R⁰ (FractionRing R))=c)
    {m k : ℤ} {f : (FractionRing R)ˣ}
    (rel : (A/D)^k*toPrincipalIdeal R (FractionRing R) f=(P/C)^m)
    {num den : R} (dn : den≠0)
    (repr : (f:FractionRing R)=algebraMap R (FractionRing R) num /
      algebraMap R (FractionRing R) den) :
    Ideal.span {num}*((a^k.toNat*d^(-k).toNat)*(c^m.toNat*p^(-m).toNat)) =
      Ideal.span {den}*((d^k.toNat*a^(-k).toNat)*(p^m.toNat*c^(-m).toNat)) := by
  let L : Ideal R := (a^k.toNat*d^(-k).toNat)*(c^m.toNat*p^(-m).toNat)
  let I : Ideal R := (d^k.toNat*a^(-k).toNat)*(p^m.toNat*c^(-m).toNat)
  let S := FractionalIdeal R⁰ (FractionRing R)
  have E : FractionalIdeal.spanSingleton R⁰ (f : FractionRing R)*(L:S)=(I:S) := by
    have H := congrArg (fun u : Sˣ => (u:S)) (clear_signed A D P C _ m k rel)
    simpa only [Units.val_mul,Units.val_pow_eq_pow_val,coe_toPrincipalIdeal,ha,hd,hp,hc,
      FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_pow,L,I] using H
  have nz : algebraMap R (FractionRing R) den≠0 := by
    simpa only [map_zero] using (IsFractionRing.injective R (FractionRing R)).ne dn
  have H := congrArg (fun u : S => FractionalIdeal.spanSingleton R⁰
    (algebraMap R (FractionRing R) den)*u) E
  rw [←mul_assoc,FractionalIdeal.spanSingleton_mul_spanSingleton,repr,
    mul_comm (algebraMap R (FractionRing R) den),div_mul_cancel₀ _ nz] at H
  apply FractionalIdeal.coeIdeal_injective (K:=FractionRing R)
  simpa only [FractionalIdeal.coeIdeal_mul,FractionalIdeal.coeIdeal_span_singleton,L,I] using H

#print axioms clear_principal_relation

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel

