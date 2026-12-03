import Mathlib.Tactic

/-! Explicit cuboid twist and the three square classes of a chosen half-point. -/
namespace MagicSquareLineForms

/-- The seven standard linear forms evaluated in cuboid coordinates.
The displayed factors are squares of the actual (possibly halved) cell roots. -/
theorem cuboid_twist {m a b d e k c pp pm mp mm : ℚ}
    (hm : m = e^2) (ha : a = d*k^2) (hc : m+a = c^2)
    (hpp : m+a+b = pp^2) (hpm : m+a-b = pm^2)
    (hmp : m-a+b = mp^2) (hmm : m-a-b = mm^2) :
    ∃ X Y Z : ℚ, X = e^2 ∧ Y = d*k^2 ∧ Z = -2*(pm/2)^2 ∧
      X+Y = c^2 ∧ X+Z = 2*(mp/2)^2 ∧ Y+Z = -2*(mm/2)^2 ∧
      X+Y+Z = 2*(pp/2)^2 := by
  refine ⟨m, a, -(m+a-b)/2, hm, ha, ?_, hc, ?_, ?_, ?_⟩ <;> linarith

/-- Tangent and descent identities on y² = x³ - d²x. When the three
roots are positive the ordinate V is nonzero and the slope is x+w+y. -/
theorem half_point {x w y d : ℚ} (hl : w^2-x^2=d) (hr : y^2-w^2=d) :
    let U := (w+x)*(w+y)
    let V := (w+x)*(w+y)*(x+y)
    let L := x+w+y
    U-d = (w+x)*(x+y) ∧ U+d = (w+y)*(x+y) ∧
      V^2 = U*(U-d)*(U+d) ∧ 2*V*L = 3*U^2-d^2 ∧
      L^2-2*U = w^2 ∧ L*(U-w^2)-V = x*w*y := by
  dsimp only
  have hm : (w+x)*(w+y)-d = (w+x)*(x+y) := by linear_combination hl
  have hp : (w+x)*(w+y)+d = (w+y)*(x+y) := by linear_combination -hr
  refine ⟨hm, hp, ?_, ?_, ?_, ?_⟩
  · rw [hm, hp]
    ring
  · linear_combination (2*(w+x)*(w+y))*(hr-hl) -
      (y^2-w^2)*hl - d*hr
  · linear_combination hr-hl
  · ring

#print axioms cuboid_twist
#print axioms half_point
end MagicSquareLineForms
