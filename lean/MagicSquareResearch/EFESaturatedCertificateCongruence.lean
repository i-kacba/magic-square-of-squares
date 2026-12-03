import MagicSquareResearch.EFESaturatedCertificateAxial
import MagicSquareResearch.EFESaturatedCertificateGrid

/-! Lift the A/C sieves with a modulus divisible by each auxiliary prime
times the corresponding integral content. -/
namespace ThreePrimeResidual.EFESaturatedCertificate

open MagicSquareCenter
open FullPrime EFEFullPrime
open EFEExceptional (Matrix)

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

private theorem reduce_congr {m : ℕ} {a A : G}
    (hre : (m : ℤ) ∣ a.re - A.re) (him : (m : ℤ) ∣ a.im - A.im) :
    EFEProjective.reduce m a = EFEProjective.reduce m A := by
  apply QuadraticAlgebra.ext
  · change (a.re : ZMod m) = (A.re : ZMod m)
    apply sub_eq_zero.mp
    rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hre
  · change (a.im : ZMod m) = (A.im : ZMod m)
    apply sub_eq_zero.mp
    rw [← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact him

private def shift (c : G) (z : ℤ) : G := ⟨c.re+z, c.im⟩

private theorem axis_shift (im : Bool) (a c : G) (z : ℤ) :
    axisValue (some im) a (shift c z) + axisValue (some im) a (shift c (-z)) -
        2*axisValue (some im) a c =
      2*z^2*(if im then 2*a.re*a.im else a.re^2-a.im^2) := by
  cases im <;> simp [axisValue, shift, pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

/-- Some lift of the same residue coordinates has nonzero axial factor.
Only the residue of the lift will be used in the projective test. -/
private theorem bump_axis (axis : Option Bool) {m : ℕ} (hm : m ≠ 0) {a c : G}
    (hRe : a.re^2-a.im^2 ≠ 0) (hIm : 2*a.re*a.im ≠ 0) :
    ∃ C : G, (m : ℤ) ∣ C.re-c.re ∧ C.im=c.im ∧ axisValue axis a C ≠ 0 := by
  cases axis with
  | none => exact ⟨c, by simp, rfl, by simp [axisValue]⟩
  | some im =>
    by_cases h0 : axisValue (some im) a c = 0
    · by_cases hp : axisValue (some im) a (shift c m) = 0
      · refine ⟨shift c (-(m : ℤ)), ⟨-1, ?_⟩, rfl, ?_⟩
        · change c.re + -(m : ℤ) - c.re = (m : ℤ) * -1
          ring
        · intro hn
          have e := axis_shift im a c (m : ℤ)
          rw [h0, hp, hn] at e
          have hK : (if im then 2*a.re*a.im else a.re^2-a.im^2) ≠ 0 := by
            cases im <;> assumption
          have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast hm
          exact (mul_ne_zero (mul_ne_zero (by decide : (2:ℤ) ≠ 0) (pow_ne_zero _ hm')) hK)
            (by simpa only [add_zero, mul_zero, sub_zero] using e.symm)
      · exact ⟨shift c m, by simp [shift], rfl, hp⟩
    · exact ⟨c, by simp, rfl, h0⟩

private theorem eval_mod_ne {l : ℕ} [Fact l.Prime] {c : G} {ks : List ℤ}
    (hc : EFEProjective.reduce l c ≠ 0) (hroot : NoRoot l ks) :
    (↑(eval (R := ℤ) ks c.re c.im) : ZMod l) ≠ 0 := by
  rw [eval_cast]
  change eval ks (EFEProjective.reduce l c).re (EFEProjective.reduce l c).im ≠ 0
  obtain ⟨d, C, hd, he⟩ := EFEProjective.normalize_projective hc
  rw [he, EFEProjective.scalar_re, EFEProjective.scalar_im, eval_scale]
  exact mul_ne_zero (pow_ne_zero _ hd) (hroot C)

private theorem det_ne_of_congr {p r m : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p ≠ r)
    (po : p%2=1) (hm : m ≠ 0) {a A c : G} (na : normZ a = p) (nc : normZ c = r)
    (hRe : A.re^2-A.im^2 ≠ 0) (hIm : 2*A.re*A.im ≠ 0)
    (hre : (m : ℤ) ∣ a.re-A.re) (him : (m : ℤ) ∣ a.im-A.im)
    {d : Data} {first s t v : Bool} (hd : d.Valid first s t v A)
    (hk : d.axis = axisKind first s t v) (lifted : (d.l : ℤ)*d.content ∣ (m : ℤ)) :
    det first s t v a c ≠ 0 := by
  obtain ⟨hl, hcontent, _, hidentity, hroot⟩ := hd
  let _ : Fact d.l.Prime := ⟨hl⟩
  have axes := EFESaturatedAxes.coords_ne hp hr pr po na nc
  have hax : axisValue (axisKind first s t v) a c ≠ 0 := by
    cases e : axisKind first s t v with
    | none => simp [axisValue]
    | some im => cases im <;> simp [axisValue, axes.1, axes.2]
  obtain ⟨C, hCr, hCi, hCa⟩ := bump_axis (axisKind first s t v) hm (c := c) hRe hIm
  have hCi' : (m : ℤ) ∣ C.im-c.im := by simp [hCi]
  have hspecial : cofactor first s t v A C = d.content * eval d.coeffs C.re C.im := by
    apply mul_left_cancel₀ hCa
    rw [← det_factor]
    cases C
    simpa only [hk, mul_assoc, mul_comm d.content (axisValue (axisKind first s t v) A _)]
      using hidentity _ _
  intro zero
  have hzero : cofactor first s t v a c = 0 := (mul_eq_zero.mp ((det_factor _ _ _ _ _ _).symm.trans zero)).resolve_left hax
  have hcongr := cofactor_congr m first s t v (reduce_congr hre him)
    (reduce_congr hCr hCi').symm
  have hz : (↑(cofactor first s t v A C) : ZMod m) = 0 := by
    rw [← hcongr, hzero, Int.cast_zero]
  have dvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  rw [hspecial] at dvd
  obtain ⟨k, hk'⟩ := lifted.trans dvd
  have dvdeval : (d.l : ℤ) ∣ eval d.coeffs C.re C.im := by
    refine ⟨k, mul_left_cancel₀ hcontent.ne' ?_⟩
    calc
      d.content * eval d.coeffs C.re C.im = (d.l : ℤ)*d.content*k := hk'
      _ = d.content*((d.l : ℤ)*k) := by ring
  have hdvd : (d.l : ℤ) ∣ (m : ℤ) := (dvd_mul_right (d.l : ℤ) d.content).trans lifted
  have notzero : EFEProjective.reduce d.l C ≠ 0 := by
    rw [reduce_congr (hdvd.trans hCr) (hdvd.trans hCi')]
    exact EFEProjective.reduce_ne_zero_of_prime_norm hl.one_lt hr nc
  exact eval_mod_ne notzero hroot ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvdeval)

/-- A common modulus for both the B/D projective tables and the A/C
tables before cancellation of their content. -/
def congruenceModulus : ℕ := 12 * 3 * 7 * 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 * 41 * 43 * 53

theorem congruenceModulus_ne : congruenceModulus ≠ 0 := by decide

private theorem bd_dvd_modulus : (EFEProjective.auxiliaryModulus : ℤ) ∣ (congruenceModulus : ℤ) := by
  decide

private theorem table_modulus (i : Fin 8) (first s t v : Bool) :
    let d := table i first s t v
    d.axis = axisKind first s t v ∧ (d.l : ℤ)*d.content ∣ (congruenceModulus : ℤ) := by
  fin_cases i <;> cases first <;> cases s <;> cases t <;> cases v <;> decide

/-- Explicit residue classes of the actual Gaussian generator a. -/
def InListedClass (i : Fin 8) (a : G) : Prop :=
  (congruenceModulus : ℤ) ∣ a.re-(generator i).re ∧
  (congruenceModulus : ℤ) ∣ a.im-(generator i).im

theorem frame_nonzero_of_congruence (i : Fin 8) {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pr : p ≠ r) (po : p%2=1) (first : Bool) {a : G} (na : normZ a = p)
    (h : InListedClass i a) :
    FrameNonzero first r a := by
  intro c nc s t v
  have hRe : (generator i).re^2-(generator i).im^2 ≠ 0 := by fin_cases i <;> decide
  have hIm : 2*(generator i).re*(generator i).im ≠ 0 := by fin_cases i <;> decide
  have ⟨hAxis, hDiv⟩ := table_modulus i first s t v
  exact det_ne_of_congr hp hr pr po congruenceModulus_ne na nc hRe hIm h.1 h.2
    (table_valid i first s t v) hAxis hDiv

/-- All four actual EFE matrices on any primitive p²qr grid whose Gaussian
generator of norm p lies in a listed residue class. -/
theorem primitive_grid_avoids_congruent_efe (i : Fin 8) {e p q r : ℕ}
    (he : e = p^2*q*r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pr : p ≠ r)
    {x y : ℤ} (primitive : Primitive (grid ((e : ℤ)^2) x y))
    (squares : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) x y i j))
    (m : Matrix) {a b c : G} (na : normZ a = p) (nb : normZ b = q) (nc : normZ c = r)
    (h : InListedClass i a) :
    let d := fun j => |offset (EFEExceptional.column m a b c j)|
    ¬ (SamePair (d 0) (d 1) |x| |y| ∧ SamePair (d 2) (d 3) |x+y| |x-y|) := by
  apply primitive_grid_avoids_of_layout he hp hq hr primitive squares m a b c
  intro po qo ro
  have ao : Odd (normZ a) := by rw [na, Int.odd_iff]; exact_mod_cast po
  have co : Odd (normZ c) := by rw [nc, Int.odd_iff]; exact_mod_cast ro
  have hgen : generator i = EFEProjective.listedGenerator i := rfl
  have bd (d : Bool) : EFEProjective.Certificate d a := by
    apply EFEProjective.certificate_of_generator_congruence d i
    · rw [← hgen]; exact bd_dvd_modulus.trans h.1
    · rw [← hgen]; exact bd_dvd_modulus.trans h.2
  cases m
  · exact no_layout_of_frame (first := true) (a := a) (b := b) (c := c) hq qo nb nc ao co
      (frame_nonzero_of_congruence i hp hr pr po true na h)
  · exact EFEProjective.no_layout_of_certificate (d := false) (a := a) (b := b) (c := c) hq qo hr nb nc ao co (bd false)
  · exact no_layout_of_frame (first := false) (a := a) (b := b) (c := c) hq qo nb nc ao co
      (frame_nonzero_of_congruence i hp hr pr po false na h)
  · exact EFEProjective.no_layout_of_certificate (d := true) (a := a) (b := b) (c := c) hq qo hr nb nc ao co (bd true)

/-- Each named class contains an injective integer progression of
Gaussian representatives. -/
theorem listed_class_progression (i : Fin 8) :
    ∃ f : ℤ → G, Function.Injective f ∧ ∀ k, InListedClass i (f k) := by
  let m := (congruenceModulus : ℤ)
  let f := fun k : ℤ => shift (generator i) (m*k)
  refine ⟨f, ?_, ?_⟩
  · intro j k eq
    have e := congrArg Zsqrtd.re eq
    change (generator i).re + m*j = (generator i).re + m*k at e
    have hm : m ≠ 0 := by
      change (congruenceModulus : ℤ) ≠ 0
      exact_mod_cast congruenceModulus_ne
    exact mul_left_cancel₀ hm (add_left_cancel e)
  · intro k
    constructor
    · exact ⟨k, by change (generator i).re + m*k - (generator i).re = m*k; ring⟩
    · simp [f, shift]

/-- A single physical-grid exclusion for all four EFE matrices, under either
a listed first norm or one of the explicit lifted residue classes. -/
theorem primitive_grid_avoids_efe {e p q r : ℕ}
    (he : e = p^2*q*r) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (pr : p ≠ r)
    {x y : ℤ} (primitive : Primitive (grid ((e : ℤ)^2) x y))
    (squares : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) x y i j))
    (m : Matrix) {a b c : G} (na : normZ a = p) (nb : normZ b = q) (nc : normZ c = r)
    (covered : (∃ i, p = primes i) ∨ ∃ i, InListedClass i a) :
    let d := fun j => |offset (EFEExceptional.column m a b c j)|
    ¬ (SamePair (d 0) (d 1) |x| |y| ∧ SamePair (d 2) (d 3) |x+y| |x-y|) := by
  rcases covered with ⟨i, rfl⟩ | ⟨i, h⟩
  · exact primitive_grid_avoids_listed_efe i he hq hr pr primitive squares m na nb nc
  · exact primitive_grid_avoids_congruent_efe i he hp hq hr pr primitive squares m na nb nc h

#print axioms listed_class_progression
#print axioms primitive_grid_avoids_efe
#print axioms frame_nonzero_of_congruence
#print axioms primitive_grid_avoids_congruent_efe
end ThreePrimeResidual.EFESaturatedCertificate
