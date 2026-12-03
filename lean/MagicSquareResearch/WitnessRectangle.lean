import MagicSquareResearch.WitnessElliptic
import Mathlib.Data.Rat.Sqrt

namespace MagicSquares.Witness.Rectangle

def field (q k : ℚ) : ℚ := 1+k*q

def Roots (a b q r s t : ℚ) : Prop :=
  r^2 = field q a ∧ s^2 = field q b ∧ t^2 = field q (a+b)

theorem cover_equations {a b q r s t : ℚ} (ha : a ≠ 0) :
    Roots a b q r s t ↔
      r^2 = field q a ∧ b*(r^2-1) = a*(s^2-1) ∧ t^2 = r^2+s^2-1 := by
  unfold Roots field
  constructor
  · rintro ⟨hr, hs, ht⟩
    refine ⟨hr, ?_, ?_⟩
    · linear_combination b*hr-a*hs
    · linear_combination ht-hr-hs
  · rintro ⟨hr, h₁, h₂⟩
    have hs : s^2 = 1+b*q := mul_left_cancel₀ ha (by linear_combination b*hr-h₁)
    exact ⟨hr, hs, by linear_combination h₂+hr+hs⟩

def scale (a b : ℚ) : ℚ := a*b*(a+b)

def onCurve (a b : ℚ) (p : ℚ × ℚ) : Prop :=
  p.2^2 = (p.1+b*(a+b))*(p.1+a*(a+b))*(p.1+a*b)

def project (a b q r s t : ℚ) : ℚ × ℚ :=
  (scale a b*q, scale a b*r*s*t)

theorem projected_point {a b q r s t : ℚ} (h : Roots a b q r s t) :
    onCurve a b (project a b q r s t) := by
  obtain ⟨hr, hs, ht⟩ := h
  have e₁ : scale a b*q+b*(a+b) = b*(a+b)*field q a := by unfold scale field; ring
  have e₂ : scale a b*q+a*(a+b) = a*(a+b)*field q b := by unfold scale field; ring
  have e₃ : scale a b*q+a*b = a*b*field q (a+b) := by unfold scale field; ring
  dsimp only [onCurve, project]
  rw [e₁, e₂, e₃, ← hr, ← hs, ← ht]
  unfold scale
  ring

private def reflectedThird (a b : ℚ) (p : ℚ × ℚ) (otherX m : ℚ) : ℚ × ℚ :=
  let z := m^2-((a+b)^2+a*b)-p.1-otherX
  (z, -p.2-m*(z-p.1))

private def tangent (a b : ℚ) (p : ℚ × ℚ) : ℚ × ℚ :=
  let m := (3*p.1^2+2*((a+b)^2+a*b)*p.1+2*scale a b*(a+b))/(2*p.2)
  reflectedThird a b p p.1 m

private def secant (a b : ℚ) (p o : ℚ × ℚ) : ℚ × ℚ :=
  reflectedThird a b p o.1 ((o.2-p.2)/(o.1-p.1))

def offsets (a b : ℚ) : Fin 3 → Fin 3 → ℚ :=
  ![![a, -a-b, b], ![b-a, 0, a-b], ![-b, a+b, -a]]

def grid (a b q : ℚ) (i j : Fin 3) : ℚ := field q (offsets a b i j)

def missing (a b q : ℚ) : Fin 5 → ℚ :=
  ![field q (-a), field q (-b), field q (-a-b), field q (a-b), field q (b-a)]

private theorem grid_eq_board (a b q : ℚ) :
    grid a b q = Elliptic.board (1+a*q) 1 (1-a*q) (-(b*q)) := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [grid, field, offsets, Elliptic.board] <;> ring

theorem grid_sums (a b q : ℚ) :
    (∀ i, ∑ j, grid a b q i j = 3) ∧ (∀ j, ∑ i, grid a b q i j = 3) ∧
    (grid a b q 0 0 + grid a b q 1 1 + grid a b q 2 2 = 3) ∧
    (grid a b q 0 2 + grid a b q 1 1 + grid a b q 2 0 = 3) := by
  rw [grid_eq_board]
  obtain ⟨hr, hc, hd⟩ := Elliptic.board_seven_sums (1+a*q) 1 (1-a*q) (-(b*q))
  have he : (1+a*q)+1+(1-a*q) = 3 := by ring
  rw [he] at hr hc hd
  refine ⟨hr, hc, hd, ?_⟩
  rw [← he]
  exact (Elliptic.board_last_diagonal_iff _ _ _ _).mpr (by ring)

def InRange (a b q : ℚ) : Prop :=
  0 < a ∧ a < b ∧ b ≠ 2*a ∧ 0 < q ∧ (a+b)*q < 1

theorem grid_positive_distinct {a b q : ℚ} (h : InRange a b q) :
    (∀ i j, 0 < grid a b q i j) ∧ (grid a b q).Injective2 := by
  obtain ⟨ha, hab, hneq, hq, ht⟩ := h
  have hpa : 0 < a*q := mul_pos ha hq
  have hpab : a*q < b*q := mul_lt_mul_of_pos_right hab hq
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [grid, field, offsets] <;>
      nlinarith only [ht, hpa, hpab]
  · have hs : 1+a*q = 1-(-(a*q)) := by ring
    have h' : (-(b*q) : ℚ) ≠ 2 * (-(a*q)) := by
      intro h
      apply hneq
      apply mul_right_cancel₀ (ne_of_gt hq)
      linear_combination -h
    have ht' : 1-a*q = 1+(-(a*q)) := by ring
    rw [grid_eq_board, hs, ht']
    exact (Elliptic.board_distinct_iff 1 (-(a*q)) (-(b*q))).2
      ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
        Ne.symm h', by linarith⟩

theorem completion_iff_missing {a b q : ℚ}
    (ha : IsSquare (field q a)) (hb : IsSquare (field q b)) (hc : IsSquare (field q (a+b))) :
    (∀ i j, IsSquare (grid a b q i j)) ↔ ∀ i, IsSquare (missing a b q i) := by
  constructor
  · intro h i
    fin_cases i
    · exact h 2 2
    · exact h 2 0
    · exact h 0 1
    · exact h 1 2
    · exact h 1 0
  · intro h i j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact h 2
    · exact hb
    · exact h 4
    · exact ⟨1, by simp [grid, offsets, field]⟩
    · exact h 3
    · exact h 1
    · exact hc
    · exact h 0

private def a : ℚ := 78624
private def b : ℚ := 99125
private def seedQ : ℚ := 1/532900
private def seedP : ℚ × ℚ := project a b seedQ (391/365) (159/146) (843/730)
private def doubledP : ℚ × ℚ := tangent a b seedP
private def shiftedMinus : ℚ × ℚ := secant a b doubledP (0, -(scale a b))
private def shiftedPlus : ℚ × ℚ := secant a b doubledP (0, scale a b)
private def minusQ : ℚ := shiftedMinus.1 / scale a b
private def plusQ : ℚ := shiftedPlus.1 / scale a b

theorem seed_has_five_squares :
    728^2+(54 : ℚ)^2 = 730^2 ∧ a = 2*728*54 ∧
    a/48 = 795+843 ∧ (843 : ℚ)-795 = 48 ∧
    b = 795^2-730^2 ∧ InRange a b seedQ ∧
    Roots a b seedQ (391/365) (159/146) (843/730) ∧
    missing a b seedQ 0 = (337/365)^2 ∧
    (∀ i, IsSquare (missing a b seedQ i) ↔ i = 0) := by
  unfold InRange Roots
  decide +kernel

theorem tangent_and_secant_lifts :
    onCurve a b seedP ∧ seedP.2 ≠ 0 ∧ onCurve a b (0, scale a b) ∧
    onCurve a b (0, -(scale a b)) ∧
    onCurve a b doubledP ∧ doubledP.1 ≠ 0 ∧
    shiftedMinus = project a b minusQ (12674764457/10912714055)
      (2619060294/2182542811) (14596206582/10912714055) ∧
    shiftedPlus = project a b plusQ (2182550245/2432701097)
      (12674764457/14596206582) (-(10912714055/14596206582)) ∧
    Roots a b minusQ (12674764457/10912714055) (2619060294/2182542811)
      (14596206582/10912714055) ∧
    Roots a b plusQ (2182550245/2432701097) (12674764457/14596206582)
      (-(10912714055/14596206582)) := by
  unfold onCurve Roots
  decide +kernel

theorem exact_remainder_for_both_secants :
    1/minusQ = 119087328046194543025/528621362360551 ∧ InRange a b minusQ ∧
    minusQ ≠ seedQ ∧
    1/plusQ = -(213049246584420122724/528621362360551) ∧ plusQ < 0 ∧
    (∀ i, ¬ IsSquare (missing a b minusQ i)) ∧
    (∀ i, ¬ IsSquare (missing a b plusQ i)) := by
  unfold InRange
  decide +kernel

theorem integer_rectangle_from_secant :
    let s : ℚ := 528621362360551
    let x := s/minusQ
    x = 10912714055^2 ∧
    x+s*a = 12674764457^2 ∧
    x+s*b = 13095301470^2 ∧
    x+s*(a+b) = 14596206582^2 := by
  decide +kernel

theorem second_secant_is_reflection :
    tangent a b (0, scale a b) = (-(a*b), 0) ∧
    secant a b shiftedMinus (-(a*b), 0) = shiftedPlus ∧
    1/plusQ = -(1/minusQ)-(a+b) := by
  decide +kernel

#print axioms cover_equations
#print axioms projected_point
#print axioms grid_sums
#print axioms grid_positive_distinct
#print axioms completion_iff_missing
#print axioms seed_has_five_squares
#print axioms tangent_and_secant_lifts
#print axioms exact_remainder_for_both_secants
#print axioms integer_rectangle_from_secant
#print axioms second_secant_is_reflection

end MagicSquares.Witness.Rectangle
