import Mathlib

/-! Elliptic quotients of the diagonal plane sections after the fourth-power lift. -/

namespace MagicSquares.Witness.EdgeSieve

/-- Certificate for the map associated to a diagonal quartic
`a*x^4 + b = c*z^4`, with affine denominator coordinate 1. -/
theorem diagonal_quartic_to_elliptic {a b c x z : ℚ} (h : a*x^4+b=c*z^4) :
    (a*c^2*x*z^2)^2 = (a*c*x^2)^3 + (a*b*c^2)*(a*c*x^2) := by
  linear_combination -(a^2*c^3*x^2)*h

/-- The abscissa in the doubling formula on `Y^2 = X^3 + B X`. -/
def quotientDoubleX (B X : ℚ) : ℚ := (X^2-B)^2/(4*X*(X^2+B))

/-- Partial arithmetic check for the duplication map. -/
theorem quotient_double_formula {B X Y : ℚ} (hY : Y^2 = X^3+B*X) (hy : Y ≠ 0) :
    ((3*X^2+B)/(2*Y))^2-2*X = quotientDoubleX B X := by
  have hn : X*(X^2+B) ≠ 0 := by
    intro h
    have hh : Y^2 = 0 := by linear_combination hY+h
    exact (pow_ne_zero _ hy) hh
  have hx : X ≠ 0 := fun h => hn (by simp [h])
  have hb : X^2+B ≠ 0 := fun h => hn (by simp [h])
  unfold quotientDoubleX
  rw [div_pow,mul_pow,hY,show (2 : ℚ)^2*(X^3+B*X) = 4*X*(X^2+B) by ring]
  field_simp [hx,hb]
  ring

/-- For each of the four diagonal plane sections, a displayed abscissa
among the collision image and its first two doubles has nontrivial
denominator. The standard Lutz–Nagell application is documented separately. -/
theorem collision_quotient_denominators :
    (-(231/4) : ℚ).den = 4 ∧
    (quotientDoubleX 5775 385).den = 16 ∧
    (-(1071/4) : ℚ).den = 4 ∧
    (quotientDoubleX 26775 85).den = 16 ∧
    (quotientDoubleX (-1335180) (-1020)).den = 4 ∧
    (quotientDoubleX (-4712400) (quotientDoubleX (-4712400) (-1020))).den = 1478094916 ∧
    (quotientDoubleX 6047580 1309).den = 4 ∧
    (quotientDoubleX (-420) (-20)).den = 4 ∧
    (quotientDoubleX (-8400) (quotientDoubleX (-8400) (-20))).den = 3020644 ∧
    (quotientDoubleX 8820 21).den = 4 := by
  decide +kernel

#print axioms diagonal_quartic_to_elliptic
#print axioms quotient_double_formula
#print axioms collision_quotient_denominators

end MagicSquares.Witness.EdgeSieve
