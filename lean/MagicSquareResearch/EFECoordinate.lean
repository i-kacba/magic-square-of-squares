import MagicSquareResearch.EFEFullPrime
import MagicSquareResearch.EFECoordinateAlgebra

namespace ThreePrimeResidual.EFECoordinate

open EFEFullPrime FullPrime
open EFECoordinateAlgebra hiding G

def frameDet (z : Fin 4 → G) (s t v : Bool) :=
  proj (errorPlus z s t) (errorMinus z s v)

def determinant (P : Pattern) (a c : G) (s t v : Bool) :=
  frameDet (strippedColumn P a c) s t v

private theorem proj_components (S T : G) : proj S T = S.re*T.im - S.im*T.re := by
  simp [proj, Zsqrtd.im_mul, sub_eq_add_neg]

/-- Fourth powers and squared norms are the only inputs needed by the stripped columns. -/
def model (P : Pattern) (A D C H : G) : Fin 4 → G :=
  match P with
  | .A => ![star (A^2)*star C, star (A^2)*C, D*A*H, A^2*C]
  | .B => ![star (A^2)*star C, star (A^2)*C, D*A*C, A^2*H]
  | .C => ![star (A^2)*star C, A^2*C, D*star A*H, A^2*star C]
  | .D => ![star (A^2)*star C, A^2*star C, D*star A*H, A^2*C]

theorem columns_model (P : Pattern) (a c : G) :
    strippedColumn P a c = model P (a^4) ((a*star a)^2) (c^4) ((c*star c)^2) := by
  funext j
  fin_cases j <;> cases P <;>
    norm_num [strippedColumn, baseColumn, strip, pWeight, qPositive, rWeight, factor,
      model, star_pow, star_mul] <;>
     simp only [show Int.toNat (2:ℤ) = 2 by decide, show Int.toNat (3:ℤ) = 3 by decide,
       show Int.toNat (4:ℤ) = 4 by decide] <;> ring

private theorem gaussian_norm_square (a : G) :
    (a * star a)^2 = (((normZ a)^2 : ℤ) : G) := by
  have he : a * star a = ((normZ a : ℤ) : G) := by
    apply Zsqrtd.ext
    · rw [Zsqrtd.re_mul, Zsqrtd.re_intCast]
      simp [normZ]
      ring
    · rw [Zsqrtd.im_mul, Zsqrtd.im_intCast]
      simp [mul_comm]
  rw [he]
  norm_cast

def axis (imag : Bool) (x : ℤ) : G := if imag then ⟨0,x⟩ else ⟨x,0⟩

private theorem axis_fourth (e : Bool) (x : ℤ) : (axis e x)^4 = ((x^4 : ℤ) : G) := by
  apply Zsqrtd.ext
  · rw [(fourth_coords _).1, Zsqrtd.re_intCast]
    cases e <;> simp [axis]
  · rw [(fourth_coords _).2, Zsqrtd.im_intCast]
    cases e <;> simp [axis]

private theorem axis_norm (e : Bool) (x : ℤ) : normZ (axis e x) = x^2 := by
  cases e <;> simp [axis,normZ]

private theorem frameDet_scale (z : Fin 4 → G) (m : ℤ) (s t v : Bool) :
    frameDet (fun j => (m : G) * z j) s t v = m^2 * frameDet z s t v := by
  cases s <;> cases t <;> cases v <;>
    simp [frameDet, proj_components, errorPlus, errorMinus, signed,
      Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

theorem determinant_left_axis (P : Pattern) (c : G) (e : Bool) (x : ℤ) (s t v : Bool) :
    determinant P (axis e x) c s t v = x^16 * determinant P 1 c s t v := by
  have hz : strippedColumn P (axis e x) c =
      fun j => ((x^8 : ℤ) : G) * strippedColumn P 1 c j := by
    rw [columns_model,columns_model,axis_fourth,gaussian_norm_square (axis e x),axis_norm]
    funext j
    fin_cases j <;> cases P <;> simp [model,star_pow] <;> ring_nf <;> simp
  unfold determinant
  rw [hz,frameDet_scale]
  ring

theorem determinant_right_axis (P : Pattern) (a : G) (e : Bool) (x : ℤ) (s t v : Bool) :
    determinant P a (axis e x) s t v = x^8 * determinant P a 1 s t v := by
  have hz : strippedColumn P a (axis e x) =
      fun j => ((x^4 : ℤ) : G) * strippedColumn P a 1 j := by
    rw [columns_model,columns_model,axis_fourth,gaussian_norm_square (axis e x),axis_norm]
    funext j
    fin_cases j <;> cases P <;> simp [model,star_pow] <;> ring
  unfold determinant
  rw [hz,frameDet_scale]
  ring

private theorem factor_mod {m : ℤ} {a b : G} (h : ModG m a b) (k j : ℤ) :
    ModG m (factor a k j) (factor b k j) :=
  (h.pow _).mul (h.star.pow _)

private theorem column_mod {m : ℤ} {a a' c c' : G} (P : Pattern)
    (ha : ModG m a a') (hc : ModG m c c') (j : Fin 4) :
    ModG m (strippedColumn P a c j) (strippedColumn P a' c' j) := by
  have hf := ((factor_mod ha 2 (pWeight j)).mul (factor_mod hc 1 (rWeight P j))).pow 2
  cases eq : qPositive P j
  · simpa [strippedColumn,baseColumn,strip,eq] using hf
  · simpa [strippedColumn,baseColumn,strip,eq] using hf.star

private theorem signed_mod {m : ℤ} {a b : G} (s : Bool) (h : ModG m a b) :
    ModG m (signed s a) (signed s b) := by
  cases s
  · exact h
  · exact h.neg

theorem determinant_mod {m : ℤ} {a a' c c' : G} (P : Pattern) (s t v : Bool)
    (ha : ModG m a a') (hc : ModG m c c') :
    determinant P a c s t v ≡ determinant P a' c' s t v [ZMOD m] := by
  have hz := column_mod P ha hc
  have hS := ((hz 0).add (signed_mod s (hz 1))).sub (signed_mod t (hz 2))
  have hT := ((hz 0).sub (signed_mod s (hz 1))).sub (signed_mod v (hz 3))
  simpa only [determinant,frameDet,proj_components,errorPlus,errorMinus] using
    (hS.1.mul hT.2).sub (hS.2.mul hT.1)

def rCoefficient (P : Pattern) (s t v : Bool) : ℤ × ℤ :=
  (frameDet (model P 1 1 ⟨1,1⟩ 0) s t v,
   frameDet (model P 1 1 ⟨0,1⟩ 1) s t v)

theorem a_one_formula (P : Pattern) (R I H : ℤ) (s t v : Bool) :
    frameDet (model P 1 1 ⟨R,I⟩ (H : G)) s t v =
      I * ((rCoefficient P s t v).1 * R + (rCoefficient P s t v).2 * H) := by
  cases P <;> cases s <;> cases t <;> cases v <;>
    norm_num [frameDet, rCoefficient, model, proj_components, errorPlus, errorMinus, signed,
      Zsqrtd.re_mul, Zsqrtd.im_mul, Matrix.cons_val_two, Matrix.cons_val_three] <;> ring_nf <;> simp

theorem r_coefficient_bounds (P : Pattern) (s t v : Bool) :
    (rCoefficient P s t v).1.natAbs ≤ 6 ∧ (rCoefficient P s t v).2 ≠ 0 ∧
      (rCoefficient P s t v).2.natAbs ≤ 3 := by
  cases P <;> cases s <;> cases t <;> cases v <;> decide

private def AB : Pattern → Bool | .A | .B => true | _ => false
private def sign (a : Bool) : ℤ := if a then -1 else 1

private def cFactor (P : Pattern) (s t v : Bool) (I D : ℤ) :=
  if AB P then
    if s then sign t * D * I else sign v * I
  else I

private def cCore (P : Pattern) (s t v : Bool) (R I D : ℤ) :=
  if AB P then
    if s then 2*(3*R^2-I^2) + sign v*(R^2+I^2)
    else -8*R*(R^2-I^2) + sign t*D*(R^2+I^2)
  else -(2*sign s+sign v)*4*R*(R^2-I^2) +
    sign t*D*((R^2+I^2)+(sign s+sign v)*(3*R^2-I^2))

theorem c_one_formula (P : Pattern) (R I D : ℤ) (s t v : Bool) :
    frameDet (model P ⟨R,I⟩ (D : G) 1 1) s t v =
      cFactor P s t v I D * cCore P s t v R I D := by
  cases P <;> cases s <;> cases t <;> cases v <;>
    norm_num [frameDet, cFactor, cCore, AB, sign, model, proj_components, errorPlus, errorMinus,
      signed, pow_two, star_mul, Zsqrtd.re_mul, Zsqrtd.im_mul,
      Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

private theorem c_core_nonzero {p : ℕ} (hp : p.Prime) (p5 : 5 ≤ p) {R I : ℤ}
    (hR : (R : ZMod p) ≠ 0) (hn : (R : ZMod p)^2 + (I : ZMod p)^2 = 0)
    (P : Pattern) (s t v : Bool) : cCore P s t v R I ((p : ℤ)^2) ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := small_cast_ne_zero (n := 2) (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := small_cast_ne_zero (n := 3) (by decide) (by omega)
  have h8 : (8 : ZMod p) ≠ 0 := by
    rw [← show (2 : ZMod p)^3 = 8 by ring]
    exact pow_ne_zero 3 h2
  have h16 : (16 : ZMod p) ≠ 0 := by
    rw [← show (2 : ZMod p)^4 = 16 by ring]
    exact pow_ne_zero 4 h2
  have hK : ((2*sign s+sign v : ℤ) : ZMod p) ≠ 0 := by
    cases s <;> cases v <;> norm_num [sign, h3]
  intro hz
  have hm : (cCore P s t v R I ((p : ℤ)^2) : ZMod p) = 0 := by rw [hz]; simp
  cases hab : AB P
  · have hre : ((cCore P s t v R I ((p : ℤ)^2) : ℤ) : ZMod p) =
        -(8 : ZMod p) * ((2*sign s+sign v : ℤ) : ZMod p) * (R : ZMod p)^3 := by
      simp only [cCore, hab]
      push_cast
      simp only [ZMod.natCast_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, add_zero]
      linear_combination 4 * (2*(sign s : ZMod p)+(sign v : ZMod p)) * (R : ZMod p) * hn
    rw [hre] at hm
    exact (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h8) hK) (pow_ne_zero 3 hR))
      hm
  · cases hs : s
    · have hre : ((cCore P s t v R I ((p : ℤ)^2) : ℤ) : ZMod p) =
          -(16 : ZMod p)*(R : ZMod p)^3 := by
        simp only [cCore, hab, if_true, hs]
        push_cast
        simp only [ZMod.natCast_self, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, add_zero]
        linear_combination 8 * (R : ZMod p) * hn
      rw [hre] at hm
      exact (mul_ne_zero (neg_ne_zero.mpr h16) (pow_ne_zero 3 hR))
        hm
    · have hre : ((cCore P s t v R I ((p : ℤ)^2) : ℤ) : ZMod p) =
          (8 : ZMod p)*(R : ZMod p)^2 := by
        simp only [cCore, hab, if_true, hs]
        push_cast
        linear_combination ((sign v : ZMod p)-2)*hn
      rw [hre] at hm
      exact (mul_ne_zero h8 (pow_ne_zero 2 hR))
        hm

theorem left_constant_nonzero {r : ℕ} (hr : r.Prime) (r5 : 5 ≤ r)
    {c : G} (hc : normZ c = r) (P : Pattern) (s t v : Bool) :
    determinant P 1 c s t v ≠ 0 := by
  obtain ⟨hR,hI,_⟩ := fourth_mod_prime hr r5 (a := c) hc
  have hRc : ¬ (r : ℤ) ∣ (c^4).re := fun h =>
    hR ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h)
  have hIc : (c^4).im ≠ 0 := fun h => hI (by simp [h])
  have he : (⟨(c^4).re,(c^4).im⟩ : G) = c^4 := by ext <;> rfl
  have hf :
      determinant P 1 c s t v =
      frameDet (model P 1 1 ⟨(c^4).re,(c^4).im⟩ (((r : ℤ)^2 : ℤ) : G)) s t v := by
    rw [determinant, columns_model, gaussian_norm_square c, hc, he]
    simp
  rw [hf,a_one_formula]
  exact affine_axis_nonzero hr r5 hRc hIc (r_coefficient_bounds P s t v).2.1
    (r_coefficient_bounds P s t v).1

theorem right_constant_nonzero {p : ℕ} (hp : p.Prime) (p5 : 5 ≤ p)
    {a : G} (ha : normZ a = p) (P : Pattern) (s t v : Bool) :
    determinant P a 1 s t v ≠ 0 := by
  obtain ⟨hR,hI,hn⟩ := fourth_mod_prime hp p5 (a := a) ha
  have hIc : (a^4).im ≠ 0 := fun h => hI (by simp [h])
  have hp₀ : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : (⟨(a^4).re,(a^4).im⟩ : G) = a^4 := by ext <;> rfl
  have hf :
      determinant P a 1 s t v =
      frameDet (model P ⟨(a^4).re,(a^4).im⟩ (((p : ℤ)^2 : ℤ) : G) 1 1) s t v := by
    rw [determinant, columns_model, gaussian_norm_square a, ha, he]
    simp
  rw [hf,c_one_formula]
  refine mul_ne_zero ?_ (c_core_nonzero hp p5 hR hn P s t v)
  have hp₂ := pow_ne_zero 2 hp₀
  cases hab : AB P <;> cases s <;> cases t <;> cases v <;>
    simp [cFactor,hab,sign,hIc,hp₂]

theorem left_coordinate_divisors {p : ℕ} (hp : p.Prime) {a c : G}
    (ha : normZ a = p) (P : Pattern) (s t v : Bool) (h : determinant P a c s t v = 0) :
    a.re*a.im ∣ determinant P 1 c s t v := by
  have hc := prime_norm_coprime hp ha
  have hm := determinant_mod P s t v (mod_real_axis a) (ModG.refl a.im c)
  have hn := determinant_mod P s t v (mod_imag_axis a) (ModG.refl a.re c)
  change determinant P a c s t v ≡ determinant P (axis false a.re) c s t v [ZMOD a.im] at hm
  change determinant P a c s t v ≡ determinant P (axis true a.im) c s t v [ZMOD a.re] at hn
  rw [h,determinant_left_axis] at hm hn
  exact hc.mul_dvd (axis_divisor hc 16 hn) (axis_divisor hc.symm 16 hm)

theorem right_coordinate_divisors {r : ℕ} (hr : r.Prime) {a c : G}
    (hc : normZ c = r) (P : Pattern) (s t v : Bool) (h : determinant P a c s t v = 0) :
    c.re*c.im ∣ determinant P a 1 s t v := by
  have hc' := prime_norm_coprime hr hc
  have hm := determinant_mod P s t v (ModG.refl c.im a) (mod_real_axis c)
  have hn := determinant_mod P s t v (ModG.refl c.re a) (mod_imag_axis c)
  change determinant P a c s t v ≡ determinant P a (axis false c.re) s t v [ZMOD c.im] at hm
  change determinant P a c s t v ≡ determinant P a (axis true c.im) s t v [ZMOD c.re] at hn
  rw [h,determinant_right_axis] at hm hn
  exact hc'.mul_dvd (axis_divisor hc' 8 hn) (axis_divisor hc'.symm 8 hm)

theorem fixed_r_bound {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (r5 : 5 ≤ r) {a c : G}
    (ha : normZ a = p) (hc : normZ c = r) (P : Pattern) (s t v : Bool)
    (h : determinant P a c s t v = 0) : (p : ℤ) ≤ determinant P 1 c s t v ^ 2 + 1 := by
  obtain ⟨hR,hI⟩ := prime_norm_coords_nondvd hp ha
  have hr0 : a.re ≠ 0 := fun he => hR (by rw [he]; exact dvd_zero _)
  have hi0 : a.im ≠ 0 := fun he => hI (by rw [he]; exact dvd_zero _)
  have hn := norm_cap hr0 hi0 (left_constant_nonzero hr r5 hc P s t v)
    (left_coordinate_divisors hp ha P s t v h)
  change normZ a ≤ _ at hn
  rwa [ha] at hn

theorem fixed_p_bound {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (p5 : 5 ≤ p) {a c : G}
    (ha : normZ a = p) (hc : normZ c = r) (P : Pattern) (s t v : Bool)
    (h : determinant P a c s t v = 0) : (r : ℤ) ≤ determinant P a 1 s t v ^ 2 + 1 := by
  obtain ⟨hR,hI⟩ := prime_norm_coords_nondvd hr hc
  have hr0 : c.re ≠ 0 := fun he => hR (by rw [he]; exact dvd_zero _)
  have hi0 : c.im ≠ 0 := fun he => hI (by rw [he]; exact dvd_zero _)
  have hn := norm_cap hr0 hi0 (right_constant_nonzero hp p5 ha P s t v)
    (right_coordinate_divisors hr hc P s t v h)
  change normZ c ≤ _ at hn
  rwa [hc] at hn

/-- The effective bounds follow directly from the existing full-prime layout test. -/
theorem bounds_of_layout {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (qo : q % 2 = 1) (p5 : 5 ≤ p) (r5 : 5 ≤ r) {a b c : G}
    (ha : normZ a = p) (hb : normZ b = q) (hc : normZ c = r)
    (ao : Odd (normZ a)) (co : Odd (normZ c)) (P : Pattern)
    (h : let d := fun j => offset (EFEFullPrime.column P a b c j); Layout (d 0) (d 1) (d 2) (d 3)) :
    ∃ s t v : Bool,
      a.re*a.im ∣ determinant P 1 c s t v ∧
      c.re*c.im ∣ determinant P a 1 s t v ∧
      (p : ℤ) ≤ determinant P 1 c s t v ^ 2 + 1 ∧
      (r : ℤ) ≤ determinant P a 1 s t v ^ 2 + 1 := by
  obtain ⟨s,t,v,hzero,_,_,_⟩ := (exact_frame hq qo P hb ao co).mp h
  have hd : determinant P a c s t v = 0 := hzero
  exact ⟨s,t,v,left_coordinate_divisors hp ha P s t v hd,
    right_coordinate_divisors hr hc P s t v hd, fixed_r_bound hp hr r5 ha hc P s t v hd,
    fixed_p_bound hp hr p5 ha hc P s t v hd⟩

#print axioms columns_model
#print axioms determinant_left_axis
#print axioms determinant_right_axis
#print axioms r_coefficient_bounds
#print axioms left_constant_nonzero
#print axioms right_constant_nonzero
#print axioms left_coordinate_divisors
#print axioms right_coordinate_divisors
#print axioms fixed_r_bound
#print axioms fixed_p_bound
#print axioms bounds_of_layout

end ThreePrimeResidual.EFECoordinate
