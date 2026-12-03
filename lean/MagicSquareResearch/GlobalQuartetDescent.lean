import MagicSquareResearch.Descent195Classes

/-! Explicit rational 2-isogeny descent for the quartic of a balanced Gaussian quartet. -/

namespace GlobalQuartet

private def Curve (x y : ℚ) : Prop := y^2 = x * (x^2-3*x+1)
private def dual (z w : ℚ) : Prop := w^2 = z*(z+1)*(z+5)
private def imageX (z : ℚ) : ℚ := (z+6+5/z)/4
private def doubleX (u : ℚ) : ℚ := (u^2-1)^2/(4*u*(u^2-3*u+1))

private theorem original_square {x y : ℚ} (hx : x ≠ 0) (hy : Curve x y) :
    ∃ s : ℚ, x = s^2 := by
  have xpos : 0 < x := by
    by_contra! h
    have H : 0 < x^2-3*x+1 := by nlinarith [sq_nonneg x]
    have := mul_neg_of_neg_of_pos (lt_of_le_of_ne h hx) H
    exact (not_lt_of_ge (sq_nonneg y)) (hy.trans_lt this)
  obtain ⟨d, _, hd, _, s, hs⟩ :=
    MagicSquareDescent195.quartic_of_point (a := -3) (b := 1) (y:=y) hx (by
      unfold Curve at hy
      norm_num
      linear_combination hy)
  rcases Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hd) with rfl | rfl
  · exact ⟨s, by simpa using hs⟩
  · norm_num at hs
    nlinarith [sq_nonneg s]

private theorem dual_lift {x y : ℚ} (hx : x ≠ 0) (hy : Curve x y) :
    ∃ z w : ℚ, z ≠ 0 ∧ dual z w ∧ imageX z = x := by
  obtain ⟨s, hs⟩ := original_square hx hy
  have hs0 : s ≠ 0 := fun h => hx (by simp [hs,h])
  let z := 2*x-3+2*y/s
  have H : (2*y/s)^2 = (2*x-3)^2-5 := by
    rw [div_pow, mul_pow, hy, ← hs]
    field_simp
    ring
  have eq : z^2-(4*x-6)*z+5=0 := by dsimp [z]; linear_combination H
  have hz : z ≠ 0 := by intro h; norm_num [h] at eq
  refine ⟨z,2*s*z,hz,?_,?_⟩
  · unfold dual
    rw [mul_pow,mul_pow,← hs]
    linear_combination -z*eq
  · unfold imageX
    field_simp
    linear_combination eq

private theorem complementary {z w : ℚ} (hz : z ≠ 0) (h : dual z w) :
    dual (5/z) (5*w/z^2) ∧ imageX (5/z) = imageX z := by
  unfold dual imageX at *
  constructor
  · rw [div_pow,mul_pow,h]
    field_simp
    ring
  · field_simp
    ring

private theorem translate {z w : ℚ} (hp : z+1 ≠ 0) (hq : z+5 ≠ 0)
    (hz : z ≠ 0) (h : dual z w) :
    let b := -(z+5)/(z+1)
    dual b (4*w/(z+1)^2) ∧ imageX b = (imageX z)⁻¹ := by
  dsimp only
  unfold dual imageX at *
  constructor
  · field_simp
    linear_combination 16*h
  · rw [show (z+6+5/z)/4=(z+1)*(z+5)/(4*z) by field_simp; ring]
    field_simp
    ring

private theorem lift_square_dual {z w t : ℚ} (hz : z ≠ 0) (h : dual z w) (ht : z=t^2) :
    ∃ u v : ℚ, u ≠ 0 ∧ v ≠ 0 ∧ Curve u v ∧ doubleX u = imageX z := by
  have ht0 : t ≠ 0 := fun eq => hz (by simp [ht,eq])
  let u := (z+3+w/t)/2
  have H : (w/t)^2 = (z+3)^2-4 := by
    rw [div_pow,h,← ht]
    field_simp
    ring
  have eq : u^2-(z+3)*u+1=0 := by dsimp [u]; linear_combination H/4
  have hu : u ≠ 0 := by intro H; norm_num [H] at eq
  refine ⟨u,t*u,hu,mul_ne_zero ht0 hu,?_,?_⟩
  · unfold Curve
    rw [mul_pow,← ht]
    linear_combination -u*eq
  · have den : u^2-3*u+1=z*u := by linear_combination eq
    have num : (u^2-1)^2=u^2*(z^2+6*z+5) := by
      linear_combination (u^2+(z+3)*u+1)*eq
    rw [doubleX,den,num,imageX]
    field_simp

private theorem negative_chart {z w t : ℚ} (hz : z ≠ 0) (hw : dual z w)
    (ht : z= -t^2) (hi : imageX z ≠ 0) :
    ∃ Z W T : ℚ, Z ≠ 0 ∧ dual Z W ∧ Z=T^2 ∧ imageX Z=(imageX z)⁻¹ := by
  have hn : (z+1)*(z+5) ≠ 0 := by
    intro H
    apply hi
    rw [imageX,show (z+6+5/z)/4=(z+1)*(z+5)/(4*z) by field_simp; ring,H,zero_div]
  obtain ⟨hp,hq⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hd,he⟩ := translate hp hq hz hw
  refine ⟨_,_,w/(t*(z+1)),div_ne_zero (neg_ne_zero.mpr hq) hp,hd,?_,he⟩
  rw [div_pow,hw,mul_pow,show t^2= -z by linarith only [ht]]
  field_simp [hp]

private theorem half {x y : ℚ} (hx : x ≠ 0) (hy : Curve x y) :
    ∃ u v : ℚ, u ≠ 0 ∧ v ≠ 0 ∧ Curve u v ∧ (doubleX u = x ∨ doubleX u = x⁻¹) := by
  obtain ⟨z,w,hz,hw,hi⟩ := dual_lift hx hy
  obtain ⟨d,_,hd,_,t,ht⟩ :=
    MagicSquareDescent195.quartic_of_point (a := 6) (b := 5) (y:=w) hz (by
      unfold dual at hw
      norm_num
      linear_combination hw)
  have ht0 : t ≠ 0 := fun eq => hz (by simp [ht,eq])
  have dd : d=1 ∨ d=5 ∨ d= -1 ∨ d= -5 := by
    have hab := Int.le_of_dvd (show (0:ℤ)<5 by decide) hd
    have hneg := Int.le_of_dvd (show (0:ℤ)<5 by decide) (neg_dvd.mpr hd)
    have lo : -5 ≤ d := by omega
    interval_cases d <;> first | (exfalso; exact (by decide : ¬(_ ∣ (5:ℤ))) hd) | decide
  suffices E : ∃ Z W T : ℚ, Z ≠ 0 ∧ dual Z W ∧ Z=T^2 ∧
      (imageX Z=x ∨ imageX Z=x⁻¹) by
    obtain ⟨Z,W,T,hZ,hW,hT,eq⟩ := E
    obtain ⟨u,v,hu,hv,he,hD⟩ := lift_square_dual hZ hW hT
    exact ⟨u,v,hu,hv,he,eq.imp (hD.trans ·) (hD.trans ·)⟩
  rcases dd with rfl | rfl | rfl | rfl <;> norm_num at ht
  · exact ⟨z,w,t,hz,hw,ht,Or.inl hi⟩
  · obtain ⟨hd',hi'⟩ := complementary hz hw
    exact ⟨5/z,_,1/t,div_ne_zero (by norm_num) hz,hd',by rw [ht]; field_simp,Or.inl (hi'.trans hi)⟩
  · obtain ⟨Z,W,T,nz,hd',hs,hi'⟩ := negative_chart hz hw ht (by rwa [hi])
    exact ⟨Z,W,T,nz,hd',hs,Or.inr (hi'.trans (congrArg Inv.inv hi))⟩
  · obtain ⟨hd',hi'⟩ := complementary hz hw
    have H := hi'.trans hi
    have K : 5/z= -(1/t)^2 := by rw [ht]; field_simp
    obtain ⟨Z,W,T,nz,hd'',hs,hi''⟩ := negative_chart (div_ne_zero (by norm_num) hz) hd' K (by rwa [H])
    exact ⟨Z,W,T,nz,hd'',hs,Or.inr (hi''.trans (congrArg Inv.inv H))⟩

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "v₂" => padicValRat 2

private theorem different_parity {s w : ℚ} (hs : s ≠ 0)
    (hw : w^2 = s^4-3*s^2+1) : v₂ s ≠ 0 := by
  intro hv
  let a := s.num
  let b : ℤ := s.den
  have ha0 : a ≠ 0 := Rat.num_ne_zero.mpr hs
  have ha : a.natAbs ≠ 0 := by omega
  have bv : padicValNat 2 a.natAbs = padicValNat 2 s.den := by
    change (↑(padicValNat 2 a.natAbs) : ℤ) - ↑(padicValNat 2 s.den) = 0 at hv
    omega
  have same : 2 ∣ a.natAbs ↔ 2 ∣ s.den := by
    rw [dvd_iff_padicValNat_ne_zero ha, dvd_iff_padicValNat_ne_zero s.den_ne_zero,bv]
  have na : ¬2 ∣ a.natAbs := by
    intro h
    exact Nat.prime_two.not_dvd_one (s.reduced.gcd_eq_one ▸ Nat.dvd_gcd h (same.mp h))
  have A : ¬(2:ℤ) ∣ a := by
    intro h
    exact na (by simpa using Int.natAbs_dvd_natAbs.mpr h)
  have B : ¬(2:ℤ) ∣ b := by
    intro h
    exact na (same.mpr (Int.natCast_dvd.mp h))
  have frac : s=(a:ℚ)/b := by simpa [a,b] using s.num_div_den.symm
  have hbq : (b:ℚ) ≠ 0 := by dsimp [b]; exact_mod_cast s.den_ne_zero
  have hQ : IsSquare ((a^4-3*a^2*b^2+b^4 : ℤ):ℚ) := by
    refine (isSquare_iff_exists_sq _).mpr ⟨w*(b:ℚ)^2,?_⟩
    push_cast
    rw [mul_pow,hw,frac]
    field_simp
  obtain ⟨n,hn⟩ := (Rat.isSquare_intCast_iff.mp hQ).exists_sq
  have hz : (a:ZMod 4)^4-3*(a:ZMod 4)^2*(b:ZMod 4)^2+(b:ZMod 4)^4=(n:ZMod 4)^2 := by
    exact_mod_cast congrArg (Int.castRingHom (ZMod 4)) hn
  have modfour : ∀ a b n : ZMod 4, a.val%2=1 → b.val%2=1 →
      a^4-3*a^2*b^2+b^4≠n^2 := by decide +kernel
  exact modfour a b n (by have := ZMod.val_intCast (n:=4) a; omega)
    (by have := ZMod.val_intCast (n:=4) b; omega) hz

private theorem unit_impossible {x y : ℚ} (hx : x ≠ 0) (hy : Curve x y) : v₂ x ≠ 0 := by
  obtain ⟨s,hs⟩ := original_square hx hy
  have hs0 : s ≠ 0 := fun h => hx (by simp [hs,h])
  have hw : (y/s)^2=s^4-3*s^2+1 := by rw [div_pow,hy,hs]; field_simp
  have h := different_parity hs0 hw
  rw [hs,padicValRat.pow]
  norm_num
  omega

private theorem smallest {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hlt : v₂ a < v₂ b) :
    a+b ≠ 0 ∧ v₂ (a+b)=v₂ a := by
  have h : a+b ≠ 0 := by
    intro eq
    have e : b = -a := by linarith
    simp [e] at hlt
  exact ⟨h,padicValRat.add_eq_of_lt h ha hb hlt⟩

private theorem double_positive_val {u : ℚ} (hu : u ≠ 0) (h : 0 < v₂ u) :
    v₂ (doubleX u) = -2-v₂ u := by
  have v3 : v₂ (-3) = 0 := by decide +kernel
  have v4 : v₂ 4 = 2 := by decide +kernel
  obtain ⟨nz3,vv3⟩ := smallest (a:= -3) (b:=u) (by norm_num) hu (by simpa only [v3] using h)
  rw [v3] at vv3
  have vm : v₂ ((-3+u)*u) = v₂ u := by rw [padicValRat.mul nz3 hu,vv3,zero_add]
  obtain ⟨nf,vf⟩ := smallest (a:=1) (b:=(-3+u)*u) one_ne_zero (mul_ne_zero nz3 hu)
    (by simpa only [padicValRat.one,vm] using h)
  have form : 1+(-3+u)*u=u^2-3*u+1 := by ring
  rw [form] at nf vf
  obtain ⟨nn,vn⟩ := smallest (a:= -1) (b:=u^2) (by norm_num) (pow_ne_zero _ hu)
    (by simp; omega)
  rw [show -1+u^2=u^2-1 by ring] at nn vn
  rw [doubleX,padicValRat.div (pow_ne_zero _ nn) (mul_ne_zero (mul_ne_zero (by norm_num) hu) nf),
    padicValRat.pow,padicValRat.mul (mul_ne_zero (by norm_num) hu) nf,
    padicValRat.mul (by norm_num) hu,v4,vn,vf]
  simp
  omega

private theorem double_inv {u : ℚ} (hu : u ≠ 0) :
    doubleX u⁻¹ = doubleX u := by
  by_cases hf : u^2-3*u+1=0
  · have hh : u⁻¹^2-3*u⁻¹+1=0 := by field_simp; linear_combination hf
    unfold doubleX
    rw [hh,hf]
    simp
  · have hh : u⁻¹^2-3*u⁻¹+1=(u^2-3*u+1)/u^2 := by field_simp; ring
    rw [doubleX,hh,doubleX]
    field_simp
    ring

private theorem double_increases {x y : ℚ} (hx : x ≠ 0) (hy : Curve x y) :
    (v₂ x).natAbs < (v₂ (doubleX x)).natAbs := by
  rcases lt_or_gt_of_ne (unit_impossible hx hy) with h | h
  · have H := double_positive_val (inv_ne_zero hx) (show 0<v₂ x⁻¹ by simpa using h)
    rw [double_inv hx,padicValRat.inv] at H
    omega
  · have H := double_positive_val hx h
    omega

/-- All rational affine points of the original 2-isogeny model have x=0. -/
theorem curve_zero {x y : ℚ} (hy : y^2=x*(x^2-3*x+1)) : x=0 := by
  by_contra hx
  let P (n : ℕ) := ∃ x y : ℚ, x ≠ 0 ∧ Curve x y ∧ (v₂ x).natAbs=n
  have E : ∃ n, P n := ⟨_,x,y,hx,hy,rfl⟩
  classical
  obtain ⟨a,b,ha,hb,hm⟩ := Nat.find_spec E
  obtain ⟨u,v,hu,_,he,hD⟩ := half ha hb
  have lt := double_increases hu he
  have hlt : (v₂ u).natAbs < Nat.find E := by
    rcases hD with H | H <;> simpa only [H,padicValRat.inv,Int.natAbs_neg,hm] using lt
  exact (Nat.not_lt_of_ge (Nat.find_min' E ⟨u,v,hu,he,rfl⟩)) hlt

theorem quartic_zero {k w : ℚ} (hw : w^2=k^4-3*k^2+1) : k=0 := by
  have h := curve_zero (x:=k^2) (y:=k*w) (by rw [mul_pow,hw]; ring)
  exact sq_eq_zero_iff.mp h

#print axioms curve_zero
#print axioms quartic_zero

end GlobalQuartet
