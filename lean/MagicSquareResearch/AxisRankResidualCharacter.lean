import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebraic and finite steps of `thm:axis-character` in `Manuscript.tex`
(Theorem 3.1): no relation among the three axis points has coefficient
magnitudes 1, 2, 3 in any order.

`three_division_square` is the step from the 3-division polynomial of
`y² = x³ - U²x` at `X` to `(U² + 3X²)² = 12X⁴`, in any commutative ring.
`three_isSquare` and `three_isSquare_zmod` conclude that `3` is the square of
`(U² + 3X²)/(2X²)` when `2` and `X` are invertible, in particular over `𝔽_p`
for `p ≥ 5`.

`signs_at_three`, `not_dvd_of_agree`, `not_dvd_at_two` and
`no_one_two_three` are the sign argument. The coefficients `cm c0 cp` sit on the lines `-1, 0, 1`, oriented
at 3. The local congruences at 3 and 2 and the characters `χ` of the line
ordinates are hypotheses. The multiplier moving line `i` from the orientation
at 3 to the orientation at 2 is `χᵢ χ₀`. The claim of the theorem gives
`χᵢ = 1` on the lines of magnitudes 1 and 3. -/

namespace MagicSquareAxisRankResidualCharacter

theorem three_division_identity {R : Type _} [CommRing R] (U X : R) :
    (U^2 + 3*X^2)^2 = 12*X^4 - (3*X^4 - 6*U^2*X^2 - U^4) := by
  ring

/-- A zero of the 3-division polynomial gives `(U² + 3X²)² = 12X⁴`. -/
theorem three_division_square {R : Type _} [CommRing R] {U X : R}
    (h : 3*X^4 - 6*U^2*X^2 - U^4 = 0) : (U^2 + 3*X^2)^2 = 12*X^4 := by
  linear_combination -h

/-- With `2` and `X` invertible, `3` is the square of `(U² + 3X²)/(2X²)`. -/
theorem three_isSquare {K : Type _} [Field K] {U X : K} (two : (2 : K) ≠ 0) (hX : X ≠ 0)
    (h : 3*X^4 - 6*U^2*X^2 - U^4 = 0) : IsSquare (3 : K) := by
  have d : (2*X^2 : K) ≠ 0 := mul_ne_zero two (pow_ne_zero 2 hX)
  refine ⟨(U^2 + 3*X^2)/(2*X^2), ?_⟩
  rw [div_mul_div_comm, eq_div_iff (mul_ne_zero d d)]
  linear_combination h

/-- Over `𝔽_p` with `p ≠ 2`, in particular `p ≥ 5`, a nonzero root `X` makes `3` a square. -/
theorem three_isSquare_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {U X : ZMod p} (hX : X ≠ 0)
    (h : 3*X^4 - 6*U^2*X^2 - U^4 = 0) : IsSquare (3 : ZMod p) := by
  refine three_isSquare ?_ hX h
  intro h2
  have dvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
  have le := Nat.le_of_dvd (by decide) dvd
  have two_le := (Fact.out : p.Prime).two_le
  omega

/-- Coefficient magnitudes 1, 2, 3 in some order on the lines `-1, 0, 1`. -/
def Magnitudes (cm c0 cp : ℤ) : Prop :=
  (cm.natAbs = 1 ∧ c0.natAbs = 2 ∧ cp.natAbs = 3) ∨
  (cm.natAbs = 1 ∧ c0.natAbs = 3 ∧ cp.natAbs = 2) ∨
  (cm.natAbs = 2 ∧ c0.natAbs = 1 ∧ cp.natAbs = 3) ∨
  (cm.natAbs = 2 ∧ c0.natAbs = 3 ∧ cp.natAbs = 1) ∨
  (cm.natAbs = 3 ∧ c0.natAbs = 1 ∧ cp.natAbs = 2) ∨
  (cm.natAbs = 3 ∧ c0.natAbs = 2 ∧ cp.natAbs = 1)

/-- At three, `3 ∣ C₃` and `3 ∣ c₊ - c₋` when `C₃ = 0` force a common sign. -/
theorem signs_at_three {cm c0 cp : ℤ} (mag : Magnitudes cm c0 cp)
    (sum : 3 ∣ cm + c0 + cp) (ends : cm + c0 + cp = 0 → 3 ∣ cp - cm) :
    (0 < cm ∧ 0 < c0 ∧ 0 < cp) ∨ (cm < 0 ∧ c0 < 0 ∧ cp < 0) := by
  unfold Magnitudes at mag
  omega

/-- At two, if the coefficients of magnitudes 1 and 3 agree in sign, the sum is
`±4 ± 2`, so `¬ 4 ∣ C`. -/
theorem not_dvd_of_agree {cm c0 cp : ℤ} (mag : Magnitudes cm c0 cp)
    (agree : ((cm.natAbs ≠ 2 → 0 < cm) ∧ (c0.natAbs ≠ 2 → 0 < c0) ∧ (cp.natAbs ≠ 2 → 0 < cp)) ∨
      ((cm.natAbs ≠ 2 → cm < 0) ∧ (c0.natAbs ≠ 2 → c0 < 0) ∧ (cp.natAbs ≠ 2 → cp < 0))) :
    ¬ 4 ∣ cm + c0 + cp := by
  unfold Magnitudes at mag
  omega

/-- The same step with the reorientation multipliers `χᵢ χ₀` of the proof. The
lines of magnitudes 1 and 3 keep a common sign, so the reoriented sum is `±4 ± 2`. -/
theorem not_dvd_at_two {cm c0 cp χm χ0 χp : ℤ} (mag : Magnitudes cm c0 cp)
    (same : (0 < cm ∧ 0 < c0 ∧ 0 < cp) ∨ (cm < 0 ∧ c0 < 0 ∧ cp < 0))
    (hm : χm = 1 ∨ χm = -1) (h0 : χ0 = 1 ∨ χ0 = -1) (hp : χp = 1 ∨ χp = -1)
    (char_m : cm.natAbs ≠ 2 → χm = 1) (char_0 : c0.natAbs ≠ 2 → χ0 = 1)
    (char_p : cp.natAbs ≠ 2 → χp = 1) :
    ¬ 4 ∣ χm*χ0*cm + χ0*χ0*c0 + χp*χ0*cp := by
  unfold Magnitudes at mag
  rcases hm with rfl | rfl <;> rcases h0 with rfl | rfl <;> rcases hp with rfl | rfl <;> omega

/-- The sign step of Theorem 3.1: the conditions at 3 and at 2 are incompatible. -/
theorem no_one_two_three {cm c0 cp χm χ0 χp : ℤ} (mag : Magnitudes cm c0 cp)
    (sum : 3 ∣ cm + c0 + cp) (ends : cm + c0 + cp = 0 → 3 ∣ cp - cm)
    (hm : χm = 1 ∨ χm = -1) (h0 : χ0 = 1 ∨ χ0 = -1) (hp : χp = 1 ∨ χp = -1)
    (char_m : cm.natAbs ≠ 2 → χm = 1) (char_0 : c0.natAbs ≠ 2 → χ0 = 1)
    (char_p : cp.natAbs ≠ 2 → χp = 1)
    (dyadic : 4 ∣ χm*χ0*cm + χ0*χ0*c0 + χp*χ0*cp) : False :=
  not_dvd_at_two mag (signs_at_three mag sum ends) hm h0 hp char_m char_0 char_p dyadic

#print axioms three_division_identity
#print axioms three_division_square
#print axioms three_isSquare
#print axioms three_isSquare_zmod
#print axioms signs_at_three
#print axioms not_dvd_of_agree
#print axioms not_dvd_at_two
#print axioms no_one_two_three

end MagicSquareAxisRankResidualCharacter
