import MagicSquareResearch.WitnessElliptic
import Mathlib.Data.Rat.Sqrt

/-! The quotient parameter for the three sections of Johnstone–Spearman,
Canadian Mathematical Bulletin 53 (2010), pp. 661–666. -/

namespace MagicSquares.Witness.RankThree

open Elliptic

def quotient (t : ℚ) : ℚ := t^2+4/t^2

theorem quotient_gt_four {t : ℚ} (ht : t ≠ 0) : 4 < quotient t := by
  have hne : t^2 - 2 ≠ 0 := by
    intro h
    apply (by decide +kernel : ¬ IsSquare (2 : ℚ))
    exact ⟨t, by nlinarith only [h]⟩
  have hpos : 0 < (t^2-2)^2/t^2 :=
    div_pos (sq_pos_of_ne_zero hne) (sq_pos_of_ne_zero ht)
  have heq : quotient t - 4 = (t^2-2)^2/t^2 := by
    unfold quotient
    field_simp
    ring
  rw [← heq] at hpos
  linarith

theorem quotient_root_formulas {t w : ℚ} (ht : t ≠ 0) (hw : w^2=t^4+14*t^2+4) :
    (t-2/t)^2=quotient t-4 ∧ (t+2/t)^2=quotient t+4 ∧ (w/t)^2=quotient t+14 := by
  unfold quotient
  refine ⟨?_, ?_, ?_⟩
  · field_simp; ring
  · field_simp; ring
  · field_simp; nlinarith only [hw]

theorem quotient_lift_iff (q : ℚ) :
    (∃ t w : ℚ, t ≠ 0 ∧ w^2 = t^4+14*t^2+4 ∧ q = quotient t) ↔
      IsSquare (q-4) ∧ IsSquare (q+4) ∧ IsSquare (q+14) := by
  constructor
  · rintro ⟨t, w, ht, hw, rfl⟩
    obtain ⟨ha, hb, hc⟩ := quotient_root_formulas ht hw
    exact ⟨⟨t-2/t, by simpa only [pow_two] using ha.symm⟩,
      ⟨t+2/t, by simpa only [pow_two] using hb.symm⟩,
      ⟨w/t, by simpa only [pow_two] using hc.symm⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨r, hr⟩⟩
    let t := (b+a)/2
    let s := (b-a)/2
    have hts : t*s = 2 := by dsimp [t, s]; nlinarith only [ha, hb]
    have ht : t ≠ 0 := by intro hz; rw [hz, zero_mul] at hts; norm_num at hts
    have hs : 2/t = s := (div_eq_iff ht).mpr (by rw [mul_comm, hts])
    have hsquare : (2/t)^2 = 4/t^2 := by rw [div_pow]; norm_num
    have hq : q = quotient t := by
      unfold quotient
      rw [← hsquare, hs]
      dsimp [t, s]
      nlinarith only [ha, hb]
    have hscale : t^2*q=t^4+4 := by
      rw [hq]
      unfold quotient
      field_simp
    refine ⟨t, t*r, ht, ?_, hq⟩
    have hr' : r^2=q+14 := by nlinarith only [hr]
    rw [mul_pow, hr']
    nlinarith only [hscale]

def area (q : ℚ) : ℚ := 6*(q+2)*(q+8)

def seedX (q : ℚ) : Fin 3 → ℚ := ![-36*(q+8), 12*(q+2)^2, -36*(q+2)]

def seedY (q a b d : ℚ) : Fin 3 → ℚ :=
  ![36*a*(q+8)^2, 36*a*b*(q+2)^2, 36*d*(q+2)^2]

theorem quotient_seeds_on_curve {q a b d : ℚ}
    (ha : a^2 = q-4) (hb : b^2 = q+4) (hd : d^2 = q+14) :
    ∀ i, OnCurve (area q) (seedX q i) (seedY q a b d i) := by
  have hab : a^2*b^2=(q-4)*(q+4) := by rw [ha,hb]
  intro i
  fin_cases i <;> simp [OnCurve, area, seedX, seedY]
  · linear_combination 1296*(q+8)^4*ha
  · linear_combination 1296*(q+2)^4*hab
  · linear_combination 1296*(q+2)^4*hd

def numerator {R : Type} [CommRing R] (q : R) : Fin 3 → R :=
  ![((q+2)^2+36)^2*(q+4)*(q+14),
    (4*(q+2)^2+(q+8)^2)^2*(q+14),
    ((q+8)^2+36)^2*(q^2-16)]

def denominator (q : ℚ) : ℚ := 4*(q-4)*(q+4)*(q+14)

def abscissa (q : ℚ) (i : Fin 3) : ℚ := numerator q i / denominator q

theorem quotient_doubled_abscissae {q a b d : ℚ} (hq : 4 < q)
    (ha : a^2 = q-4) (hb : b^2 = q+4) (hd : d^2 = q+14) :
    ∀ i, abscissa q i = doubledX (area q) (seedX q i) (seedY q a b d i) := by
  have h₀ : a ≠ 0 := by intro h; rw [h] at ha; linarith
  have h₁ : b ≠ 0 := by intro h; rw [h] at hb; linarith
  have h₂ : d ≠ 0 := by intro h; rw [h] at hd; linarith
  have h4 : q-4 ≠ 0 := ne_of_gt (by linarith)
  have h4' : q+4 ≠ 0 := ne_of_gt (by linarith)
  have h14 : q+14 ≠ 0 := ne_of_gt (by linarith)
  have h2 : q+2 ≠ 0 := ne_of_gt (by linarith)
  have h8 : q+8 ≠ 0 := ne_of_gt (by linarith)
  intro i
  fin_cases i <;> simp [abscissa, numerator, denominator, doubledX, centerRoot, area, seedX, seedY]
  all_goals rw [div_pow]
  · have h : (2*(36*a*(q+8)^2))^2 = 5184*(q-4)*(q+8)^4 := by
      linear_combination 5184*(q+8)^4*ha
    rw [h]
    field_simp
    ring
  · have hab : a^2*b^2=(q-4)*(q+4) := by rw [ha,hb]
    have h : (2*(36*a*b*(q+2)^2))^2 = 5184*(q-4)*(q+4)*(q+2)^4 := by
      linear_combination 5184*(q+2)^4*hab
    rw [h]
    field_simp
    ring
  · have h : (2*(36*d*(q+2)^2))^2 = 5184*(q+14)*(q+2)^4 := by
      linear_combination 5184*(q+2)^4*hd
    rw [h]
    field_simp
    ring

private def sourceA (u v : ℚ) : ℚ := u^4+2*u^2*v^2+4*v^4
private def sourceB (u v : ℚ) : ℚ := u^4+8*u^2*v^2+4*v^4

def sourceArea (u v : ℚ) : ℚ := 6*sourceA u v*sourceB u v

def sourceX (u v : ℚ) : Fin 3 → ℚ :=
  ![-36*u^2*v^2*sourceB u v, 12*(sourceA u v)^2, -36*u^2*v^2*sourceA u v]

def sourceY (u v w : ℚ) : Fin 3 → ℚ :=
  ![36*u*v*(u^2-2*v^2)*(sourceB u v)^2,
    36*(u^4-4*v^4)*(sourceA u v)^2, 36*u*v^3*(sourceA u v)^2*w]

/-- The source sections are exactly the quotient sections after square
scaling with factor `(u*v)^2` on the center root. -/
theorem source_sections_scale {u v w : ℚ} (hu : u ≠ 0) (hv : v ≠ 0) :
    let t := u/v
    let q := quotient t
    sourceArea u v = (u*v)^4*area q ∧
      ∀ i, sourceX u v i = (u*v)^4*seedX q i ∧
        sourceY u v w i = (u*v)^6*seedY q (t-2/t) (t+2/t) (w/t) i := by
  let t := u/v
  let q := quotient t
  have ha : sourceA u v = (u*v)^2*(q+2) := by
    dsimp [sourceA, q, quotient, t]
    field_simp; ring
  have hb : sourceB u v = (u*v)^2*(q+8) := by
    dsimp [sourceB, q, quotient, t]
    field_simp; ring
  have hm : u^2-2*v^2 = (u*v)*(t-2/t) := by dsimp [t]; field_simp
  have hp : u^2+2*v^2 = (u*v)*(t+2/t) := by dsimp [t]; field_simp
  have hw : u*v^3*w = (u*v)^2*(w/t) := by dsimp [t]; field_simp
  have h₄ : u^4-4*v^4 = (u^2-2*v^2)*(u^2+2*v^2) := by ring
  refine ⟨?_, ?_⟩
  · rw [sourceArea, ha, hb]
    dsimp [area]
    ring
  · intro i
    fin_cases i <;> constructor
    all_goals try (simp [sourceX, sourceY, seedX, seedY, ha, hb, h₄, hm, hp]; ring1)
    change 36*u*v^3*(sourceA u v)^2*w = (u*v)^6*(36*(w/t)*(q+2)^2)
    calc
      _ = 36*(u*v^3*w)*(sourceA u v)^2 := by ring
      _ = _ := by rw [hw, ha]; ring

theorem doubled_abscissa_scale (s c x y : ℚ) (hs : s ≠ 0) (hy : y ≠ 0) :
    doubledX (s^4*c) (s^4*x) (s^6*y) = s^4*doubledX c x y := by
  dsimp [doubledX, centerRoot]
  field_simp

#print axioms quotient_gt_four
#print axioms quotient_lift_iff
#print axioms quotient_seeds_on_curve
#print axioms quotient_doubled_abscissae
#print axioms source_sections_scale
#print axioms doubled_abscissa_scale

end MagicSquares.Witness.RankThree
