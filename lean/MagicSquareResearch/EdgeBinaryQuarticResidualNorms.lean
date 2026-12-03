import MagicSquareResearch.EdgeBinaryQuarticCornerQuotients

/-! The two residual norms after a rational split of the linear factors. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open ThreePrimeResidual

private theorem norm_nonneg (z : G) : 0 ≤ normZ z := by unfold normZ; positivity

private theorem scalar_norm (k : ℤ) : normZ (k:G)=k^2 := by
  simp only [normZ,Zsqrtd.re_intCast,Zsqrtd.im_intCast,zero_pow (by decide : 2≠0),add_zero]

theorem linear_norm_sum (x y : G) :
    normZ (x+gaussianI*y)+normZ (x-gaussianI*y)=2*normZ x+2*normZ y := by
  simp [normZ,gaussianI,Zsqrtd.re_mul,Zsqrtd.im_mul]
  ring

private theorem linear_norm_difference (x y : G) :
    (4:ℤ)∣normZ (x+gaussianI*y)-normZ (x-gaussianI*y) := by
  refine ⟨x.im*y.re-x.re*y.im,?_⟩
  simp [normZ,gaussianI,Zsqrtd.re_mul,Zsqrtd.im_mul]
  ring

private theorem three_coordinates : ∀ a b : ZMod 3, a^2+b^2=0 → a=0 ∧ b=0 := by decide +kernel

private theorem three_norm (z : G) (d : (3:ℤ)∣normZ z) : (9:ℤ)∣normZ z := by
  have E := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr d
  change ((z.re^2+z.im^2 : ℤ):ZMod 3)=0 at E
  push_cast at E
  obtain ⟨a,b⟩ := three_coordinates (z.re:ZMod 3) (z.im:ZMod 3) E
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp a
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp b
  exact ⟨u^2+v^2,by unfold normZ; rw [hu,hv]; ring⟩

private theorem four_certificate : ∀ z : ZMod 4, (2*z+1)^4=1 := by decide +kernel
private theorem eight_certificate : ∀ z : ZMod 8, (5*(2*z+1))^2=1 := by decide +kernel
private theorem five_certificate : ∀ z : ZMod 5, z≠0 → z^4=1 := by decide +kernel

private theorem four_power {m : ℕ} (hm : Odd m) : (m:ZMod 4)^4=1 := by
  obtain ⟨k,hk⟩ := hm
  rw [hk,Nat.cast_add,Nat.cast_mul]
  exact four_certificate (k:ZMod 4)

private theorem eight_power {m : ℕ} (hm : Odd m) : (5*(m:ZMod 8))^2=1 := by
  obtain ⟨k,hk⟩ := hm
  rw [hk,Nat.cast_add,Nat.cast_mul]
  exact eight_certificate (k:ZMod 8)

private theorem eight_zero : ∀ a b : ZMod 8, a^2+b^2=0 → 2*a=2*b := by decide +kernel
private theorem eight_odd : ∀ a b : ZMod 8, a^2+b^2=1 → 4*a≠4*b := by decide +kernel

private theorem eight_linear {x y : G} {k : ℕ} (ko : Odd k) (ny : normZ y=(5*(k:ℤ))^2) :
    ¬ ((8:ℤ)∣normZ (x+gaussianI*y) ∧ (8:ℤ)∣normZ (x-gaussianI*y)) := by
  rintro ⟨p,m⟩
  have P := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr p
  have M := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr m
  have ep : normZ (x+gaussianI*y)=(x.re-y.im)^2+(x.im+y.re)^2 := by
    simp [normZ,gaussianI,Zsqrtd.re_mul,Zsqrtd.im_mul,sub_eq_add_neg]
  have em : normZ (x-gaussianI*y)=(x.re+y.im)^2+(x.im-y.re)^2 := by
    simp [normZ,gaussianI,Zsqrtd.re_mul,Zsqrtd.im_mul]
  rw [ep] at P
  rw [em] at M
  have Y := congrArg (fun z : ℤ => (z:ZMod 8)) ny
  change ((y.re^2+y.im^2:ℤ):ZMod 8)=_ at Y
  push_cast at P M Y
  rw [eight_power ko] at Y
  have A := eight_zero _ _ P
  have B := eight_zero _ _ M
  apply eight_odd _ _ Y
  linear_combination B-A-(y.im:ZMod 8)*(by decide : (8:ZMod 8)=0)

set_option maxRecDepth 10000 in
private theorem residual900_certificate : ∀ a : Fin 901,
    let b := 900/a.val
    a.val*b=900 → 5∣a.val → 5∣b → a.val%4=b%4 →
    (3∣a.val → 9∣a.val) → (3∣b → 9∣b) →
    (a.val=10 ∧ b=90) ∨ (a.val=90 ∧ b=10) := by
  decide +kernel

set_option maxRecDepth 10000 in
private theorem residual1600_certificate : ∀ a : Fin 1601,
    let b := 1600/a.val
    a.val*b=1600 → 5∣a.val → 5∣b → a.val%4=b%4 →
    ¬(8∣a.val ∧ 8∣b) →
    (a.val=20 ∧ b=80) ∨ (a.val=80 ∧ b=20) := by
  decide +kernel

/-- After assigning the two full rational square factors to the Gaussian
linear factors, the remaining norms are forced up to exchange. -/
theorem linear_factor_residual_norms {x y U V : G} {p q k : ℕ}
    (po : Odd p) (qo : Odd q) (ko : Odd k)
    (p5 : ¬5∣p) (q5 : ¬5∣q)
    (nx : normZ x=(5*(k:ℤ))^2) (ny : normZ y=(5*(k:ℤ))^2)
    (plus : x+gaussianI*y=((p:ℤ)^2:ℤ)*U)
    (minus : x-gaussianI*y=((q:ℤ)^2:ℤ)*V) :
    let a := (normZ U).natAbs
    let b := (normZ V).natAbs
    (p:ℤ)^4*normZ U+(q:ℤ)^4*normZ V=100*(k:ℤ)^2 ∧
      (a*b=900 → (normZ U=10 ∧ normZ V=90) ∨ (normZ U=90 ∧ normZ V=10)) ∧
      (a*b=1600 → (normZ U=20 ∧ normZ V=80) ∨ (normZ U=80 ∧ normZ V=20)) := by
  intro a b
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have A : (a:ℤ)=normZ U := by dsimp [a]; rw [Int.natCast_natAbs,abs_of_nonneg (norm_nonneg U)]
  have B : (b:ℤ)=normZ V := by dsimp [b]; rw [Int.natCast_natAbs,abs_of_nonneg (norm_nonneg V)]
  have LP : normZ (x+gaussianI*y)=(p:ℤ)^4*normZ U := by
    rw [plus,normZ_mul,scalar_norm]
    ring
  have LM : normZ (x-gaussianI*y)=(q:ℤ)^4*normZ V := by
    rw [minus,normZ_mul,scalar_norm]
    ring
  have S : (p:ℤ)^4*normZ U+(q:ℤ)^4*normZ V=100*(k:ℤ)^2 := by
    have H := linear_norm_sum x y
    rw [LP,LM,nx,ny] at H
    linear_combination H
  have PM : (p:ZMod 5)^4=1 := five_certificate _ (fun h => p5 ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have QM : (q:ZMod 5)^4=1 := five_certificate _ (fun h => q5 ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have Z : (a:ZMod 5)+(b:ZMod 5)=0 := by
    rw [←A,←B] at S
    have H := congrArg (fun z : ℤ => (z:ZMod 5)) S
    push_cast at H
    simpa [PM,QM,show (100:ZMod 5)=0 by decide] using H
  have T {N : ℕ} (e : a*b=N) (N5 : 5∣N) : 5∣a ∧ 5∣b := by
    have hz : (a:ZMod 5)*(b:ZMod 5)=0 := by
      rw [←Nat.cast_mul,e,(ZMod.natCast_eq_zero_iff _ _).mpr N5]
    rcases mul_eq_zero.mp hz with h|h
    · exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp h,
        (ZMod.natCast_eq_zero_iff _ _).mp (by simpa [h] using Z)⟩
    · exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp (by simpa [h] using Z),
        (ZMod.natCast_eq_zero_iff _ _).mp h⟩
  have P4 : a%4=b%4 := by
    have E := linear_norm_difference x y
    rw [LP,LM,←A,←B] at E
    have H := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).mpr E
    push_cast at H
    rw [four_power po,four_power qo,one_mul,one_mul,sub_eq_zero] at H
    simpa only [ZMod.val_natCast] using congrArg ZMod.val H
  have R3 (z : G) : 3∣(normZ z).natAbs → 9∣(normZ z).natAbs := by
    intro d
    exact Int.natCast_dvd.mp (three_norm z (Int.natCast_dvd.mpr d))
  have R8 : ¬ (8∣a ∧ 8∣b) := by
    rintro ⟨a8,b8⟩
    apply eight_linear ko ny
    rw [LP,LM]
    exact ⟨dvd_mul_of_dvd_right (Int.natCast_dvd.mpr a8) _,dvd_mul_of_dvd_right (Int.natCast_dvd.mpr b8) _⟩
  have data {N : ℕ} (h : a*b=N) (Np : 0<N) : a ≤ N ∧ N/a=b := by
    have ap : 0<a := by by_contra! h0; rw [show a=0 by omega,zero_mul] at h; omega
    exact ⟨Nat.le_of_dvd Np ⟨b,h.symm⟩,by rw [←h,Nat.mul_div_cancel_left _ ap]⟩
  refine ⟨S,?_,?_⟩
  · intro h
    obtain ⟨da,db⟩ := T h (by decide)
    obtain ⟨le,div⟩ := data h (by decide)
    have E := residual900_certificate ⟨a,by omega⟩
    dsimp only at E
    rw [div] at E
    rcases E h da db P4 (R3 U) (R3 V) with H|H <;> (rw [←A,←B]; simp_all)
  · intro h
    obtain ⟨da,db⟩ := T h (by decide)
    obtain ⟨le,div⟩ := data h (by decide)
    have E := residual1600_certificate ⟨a,by omega⟩
    dsimp only at E
    rw [div] at E
    rcases E h da db P4 R8 with H|H <;> (rw [←A,←B]; simp_all)

#print axioms linear_factor_residual_norms

end MagicSquareCenter.EdgeBinaryQuartic
