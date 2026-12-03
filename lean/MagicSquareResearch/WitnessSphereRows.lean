
import MagicSquareResearch.WitnessRootRotations

/-! The centre-column conic and the residual frame test at its pole. -/

namespace MagicSquares.Witness.SphereRows

open RootRotations (Grid normSq column)

def den (a b s t : ℚ) : ℚ := s^2+t^2+(a*s+b*t)^2
def ux (a b s t : ℚ) : ℚ := 2*(a*s+b*t)*s
def uy (a b s t : ℚ) : ℚ := den a b s t-2*(a*s+b*t)^2
def uz (a b s t : ℚ) : ℚ := 2*(a*s+b*t)*t

theorem den_pos {a b s t : ℚ} (h : s ≠ 0 ∨ t ≠ 0) : 0 < den a b s t := by
  rcases h with h | h <;> unfold den <;> positivity

theorem conic_param (a b s t : ℚ) :
    ux a b s t ^ 2 + uy a b s t ^ 2 + uz a b s t ^ 2 = den a b s t ^ 2 ∧
    a*ux a b s t + uy a b s t + b*uz a b s t = den a b s t := by
  constructor <;> unfold ux uy uz den <;> ring

/-- This includes the pole by choosing the tangent direction (b,-a). -/
theorem conic_cover {a b x y z : ℚ} (ha : a ≠ 0)
    (hu : x^2+y^2+z^2=1) (hm : a*x+y+b*z=1) :
    ∃ s t : ℚ, (s ≠ 0 ∨ t ≠ 0) ∧
      ux a b s t = den a b s t * x ∧ uy a b s t = den a b s t * y ∧
      uz a b s t = den a b s t * z := by
  by_cases he : x = 0 ∧ z = 0
  · obtain ⟨hx,hz⟩ := he
    have hy : y = 1 := by rw [hx, hz] at hm; simpa using hm
    refine ⟨b, -a, Or.inr (neg_ne_zero.mpr ha), ?_⟩
    simp [hx, hy, hz, ux, uy, uz, mul_comm a b]
  · have hnonzero : x ≠ 0 ∨ z ≠ 0 := by tauto
    refine ⟨x, z, hnonzero, ?_⟩
    have hh : a*x+b*z=1-y := by linarith
    have hd : den a b x z=2*(1-y) := by
      rw [den, hh]
      linear_combination hu
    refine ⟨?_, ?_, ?_⟩
    · simp [ux, hh, hd]
    · simp only [uy, hh, hd]
      ring
    · simp [uz, hh, hd]

/-- Orthogonal completion restricted to the first-column test at the pole. -/
theorem pole_left_requires_square (A : Grid ℚ) (c s : ℚ)
    (hunit : c^2+s^2=1) (hdiag : column A 0 + column A 2 = 6)
    (hleft : (A 0 0*c + A 0 2*s)^2 + (A 1 0*c + A 1 2*s)^2 +
      (A 2 0*c + A 2 2*s)^2 = 3) :
    IsSquare ((column A 0-3)^2 + (A 0 0*A 0 2+A 1 0*A 1 2+A 2 0*A 2 2)^2) := by
  let d := column A 0 - 3
  let m := A 0 0*A 0 2+A 1 0*A 1 2+A 2 0*A 2 2
  have he : d*(c^2-s^2)+m*(2*c*s) = 0 := by
    simp only [d, m, column, normSq] at hdiag ⊢
    linear_combination hleft - hdiag*s^2 - 3*hunit
  refine (isSquare_iff_exists_sq _).mpr ⟨m*(c^2-s^2)-d*(2*c*s), ?_⟩
  change d^2+m^2 = _
  linear_combination (d^2+m^2)*(c^2+s^2+1)*(-hunit) +
    (d*(c^2-s^2)+m*(2*c*s))*he

def bremner : Grid ℚ :=
  ![![373/425, 17/25, 113/85], ![1/29, 1, 41/29], ![49/125, 31/25, 143/125]]

theorem bremner_checks (i : Fin 3) :
    normSq (bremner i) = 3 ∧ column bremner 1 = 3 ∧
    column bremner 0 + column bremner 2 = 6 := by
  fin_cases i <;> decide +kernel

theorem bremner_no_left_at_pole (c s : ℚ) (hunit : c^2+s^2=1) :
    (bremner 0 0*c + bremner 0 2*s)^2 + (bremner 1 0*c + bremner 1 2*s)^2 +
      (bremner 2 0*c + bremner 2 2*s)^2 ≠ 3 := by
  intro hleft
  refine (show ¬ IsSquare
    ((column bremner 0-3)^2 +
      (bremner 0 0*bremner 0 2+bremner 1 0*bremner 1 2+bremner 2 0*bremner 2 2)^2) by
        decide +kernel) (pole_left_requires_square _ _ _ hunit (bremner_checks 0).2.2 hleft)

def columnOn (A : Grid ℚ) (x y z : ℚ) : ℚ :=
  (A 0 0*x+A 0 1*y+A 0 2*z)^2 +
  (A 1 0*x+A 1 1*y+A 1 2*z)^2 +
  (A 2 0*x+A 2 1*y+A 2 2*z)^2

private theorem columnOn_scale (A : Grid ℚ) (d x y z : ℚ) :
    columnOn A (d*x) (d*y) (d*z) = d^2 * columnOn A x y z := by
  unfold columnOn
  ring

private def residual {R : Type*} [CommRing R] (s t : R) : R :=
  758061924*t^3-3129427567*t^2*s-763577280*t*s^2-991646064*s^3

private theorem residual_mod_eleven :
    ∀ s t : ZMod 11, residual s t = 0 → s = 0 ∧ t = 0 := by
  decide +kernel

private theorem residual_scale (s t : ℚ) (hs : s ≠ 0) :
    residual s t = s^3 * residual 1 (t/s) := by
  unfold residual
  field_simp

private theorem residual_nonzero (s t : ℚ) (h : s ≠ 0 ∨ t ≠ 0) :
    residual s t ≠ 0 := by
  intro hz
  by_cases hs : s = 0
  · have ht := h.resolve_left (not_not_intro hs)
    have hlead : (758061924 : ℚ) ≠ 0 := by norm_num
    exact (mul_ne_zero hlead (pow_ne_zero 3 ht)) (by simpa [residual, hs] using hz)
  let q := t/s
  have hq : residual (1 : ℚ) q = 0 := by
    rw [residual_scale _ _ hs] at hz
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 3 hs)
  have hd : (q.den : ℚ) ≠ 0 := by have := q.den_pos; positivity
  have hcast : ((residual (q.den : ℤ) q.num : ℤ) : ℚ) =
      residual (q.den : ℚ) (q.num : ℚ) := by simp [residual]
  rw [residual_scale _ _ hd, Rat.num_div_den, hq, mul_zero] at hcast
  have hint : residual (q.den : ℤ) q.num = 0 := by exact_mod_cast hcast
  have hmod : residual (q.den : ZMod 11) (q.num : ZMod 11) = 0 := by
    have hh := congrArg (fun z : ℤ => (z : ZMod 11)) hint
    simpa [residual] using hh
  obtain ⟨hden, hnum⟩ := residual_mod_eleven _ _ hmod
  have hdd : 11 ∣ q.den := (ZMod.natCast_eq_zero_iff _ _).mp hden
  have hnd : 11 ∣ q.num.natAbs :=
    Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hnum)
  exact (by decide : ¬ 11 ∣ 1) (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd hnd hdd)

private abbrev a : ℚ := 1/29
private abbrev b : ℚ := 41/29

private def quartic (s t : ℚ) : ℚ :=
  columnOn bremner (ux a b s t) (uy a b s t) (uz a b s t) - 3 * den a b s t ^ 2

private def scale : ℚ := quartic 0 1 / (41 * 758061924)

private theorem quartic_factor (s t : ℚ) :
    quartic s t = scale * (s+41*t) * residual s t := by
  simp [quartic, scale, columnOn, bremner, ux, uy, uz, den, residual, a, b]
  ring

theorem bremner_only_middle_direction (x y z : ℚ)
    (hu : x^2+y^2+z^2=1) (hm : a*x+y+b*z=1) (hc : columnOn bremner x y z = 3) :
    x = 0 ∧ y = 1 ∧ z = 0 := by
  obtain ⟨s,t,hn,hx,hy,hz⟩ := conic_cover (by norm_num [a]) hu hm
  have hF : quartic s t = 0 := by
    unfold quartic
    rw [hx,hy,hz,columnOn_scale,hc]
    ring
  have hs : scale ≠ 0 := by decide +kernel
  have hzero : s+41*t=0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp ((quartic_factor s t).symm.trans hF)).resolve_right
      (residual_nonzero s t hn))).resolve_left hs
  have hlinear : a*s+b*t=0 := by
    dsimp [a,b]
    linear_combination (1/29 : ℚ) * hzero
  have hden := (den_pos (a := a) (b := b) hn).ne'
  have hxz : x = 0 ∧ z = 0 := by
    have h₀ : den a b s t * x = 0 := hx.symm.trans (by
      simp only [ux, hlinear, mul_zero, zero_mul])
    have h₂ : den a b s t * z = 0 := hz.symm.trans (by
      simp only [uz, hlinear, mul_zero, zero_mul])
    exact ⟨(mul_eq_zero.mp h₀).resolve_left hden, (mul_eq_zero.mp h₂).resolve_left hden⟩
  obtain ⟨rfl,rfl⟩ := hxz
  exact ⟨rfl, by simpa using hm, rfl⟩

theorem bremner_no_frame (x y z c r s : ℚ)
    (hu : x^2+y^2+z^2=1) (hm : a*x+y+b*z=1)
    (hv : c^2+r^2+s^2=1) (huv : c*x+r*y+s*z=0)
    (hc : columnOn bremner x y z = 3) :
    columnOn bremner c r s ≠ 3 := by
  obtain ⟨rfl,rfl,rfl⟩ := bremner_only_middle_direction x y z hu hm hc
  have hr : r = 0 := by simpa using huv
  subst r
  simpa only [columnOn, mul_zero, add_zero] using
    bremner_no_left_at_pole c s (by simpa using hv)

#print axioms bremner_only_middle_direction
#print axioms bremner_no_frame
#print axioms conic_param
#print axioms conic_cover
#print axioms pole_left_requires_square
#print axioms bremner_checks
#print axioms bremner_no_left_at_pole

end MagicSquares.Witness.SphereRows
