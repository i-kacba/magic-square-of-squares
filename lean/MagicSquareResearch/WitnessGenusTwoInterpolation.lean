import MagicSquareResearch.RationalCornerTests

/-! A nonsplit residual divisor for a sextic from two-seed grid interpolation. -/

namespace MagicSquares.Witness.GenusTwoInterpolation

open scoped BigOperators

private def u₀ : ℚ := 1353688916441 / 2755509200245
private def u₁ : ℚ := 12190795012381 / 12243269761045
private def v₀ : ℚ := 547347220817 / 810443882425
private def v₁ : ℚ := 5069862850097 / 3600961694425
private def du : ℚ := u₁ - u₀
private def dv : ℚ := v₁ - v₀

private def quad (c a b : ℚ) : Fin 3 → ℚ :=
  ![c + a*u₀^2 + b*v₀^2, 2*a*u₀*du + 2*b*v₀*dv, a*du^2 + b*dv^2]

private def evaluate (F : Fin 3 → ℚ) (t : ℚ) : ℚ := F 0 + F 1*t + F 2*t^2

private theorem evaluate_quad (c a b t : ℚ) :
    evaluate (quad c a b) t = c + a*(u₀+du*t)^2 + b*(v₀+dv*t)^2 := by
  simp [evaluate, quad]
  ring

-- The two interpolated fields are 1-b and 1+a-b.
private def q₁ := quad 0 2 (-1)
private def q₂ := quad 1 1 (-1)
private def q₃ := quad 2 0 (-1)

theorem interpolation_fields (t : ℚ) :
    let U := u₀ + du*t
    let V := v₀ + dv*t
    let a := V^2-U^2
    let b := 1-U^2
    1-b=U^2 ∧ 1+a-b=V^2 ∧
      evaluate q₁ t=1-a-b ∧ evaluate q₂ t=1-a ∧ evaluate q₃ t=1-a+b := by
  dsimp only [q₁, q₂, q₃]
  rw [evaluate_quad, evaluate_quad, evaluate_quad]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

private def coefficient (F G H : Fin 3 → ℚ) (n : ℕ) : ℚ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    if i.val+j.val+k.val=n then F i * G j * H k else 0

private theorem expand (F G H : Fin 3 → ℚ) (s t : ℚ) :
    evaluate F t * evaluate G t * evaluate H t / s =
      coefficient F G H 0 / s + (coefficient F G H 1 / s)*t +
      (coefficient F G H 2 / s)*t^2 + (coefficient F G H 3 / s)*t^3 +
      (coefficient F G H 4 / s)*t^4 + (coefficient F G H 5 / s)*t^5 +
      (coefficient F G H 6 / s)*t^6 := by
  norm_num [evaluate, coefficient, Fin.sum_univ_three]
  simp
  ring

private def scale : ℚ := coefficient q₁ q₂ q₃ 0
private def g (n : ℕ) : ℚ := coefficient q₁ q₂ q₃ n / scale
private def G (t : ℚ) : ℚ := evaluate q₁ t * evaluate q₂ t * evaluate q₃ t / scale

private def y : ℚ := -Rat.sqrt (G 1)
private def slope : ℚ := (g 1+2*g 2+3*g 3+4*g 4+5*g 5+6*g 6)/(2*y)
private def curvature : ℚ :=
  (g 2+3*g 3+6*g 4+10*g 5+15*g 6-slope^2)/(2*y)
private def h₃ : ℚ := y-slope+curvature-1
private def h₂ : ℚ := curvature-3*h₃
private def h₁ : ℚ := slope-2*curvature+3*h₃
private def h (t : ℚ) : ℚ := 1+h₁*t+h₂*t^2+h₃*t^3

private def K : ℚ := g 6-h₃^2
private def B : ℚ := (g 5-2*h₃*h₂+3*K)/K
private def C : ℚ := (2*h₁-g 1)/K

set_option maxHeartbeats 0 in
private theorem exact_data :
    0 < scale ∧ IsSquare scale ∧ y < 0 ∧ y^2 = G 1 ∧
    IsSquare (evaluate q₁ 0) ∧ IsSquare (evaluate q₂ 0) ∧ IsSquare (evaluate q₃ 0) ∧
    IsSquare (evaluate q₁ 1) ∧ IsSquare (evaluate q₂ 1) ∧ IsSquare (evaluate q₃ 1) ∧
    ¬IsSquare (g 6) ∧ K ≠ 0 ∧ ¬IsSquare (B^2-4*C) ∧
    g 0 = 1 ∧
    g 1 - 2*h₁ = -K*C ∧
    g 2 - h₁^2 - 2*h₂ = K*(3*C-B) ∧
    g 3 - 2*h₁*h₂ - 2*h₃ = K*(-3*C+3*B-1) ∧
    g 4 - h₂^2 - 2*h₁*h₃ = K*(C-3*B+3) ∧
    g 5 - 2*h₂*h₃ = K*(B-3) ∧
    g 6 - h₃^2 = K := by
  decide +kernel

theorem residual_factorization (t : ℚ) :
    G t-h t^2 = K*t*(t-1)^3*(t^2+B*t+C) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, e₀, e₁, e₂, e₃, e₄, e₅, e₆⟩ :=
    exact_data
  have expanded : G t = g 0+g 1*t+g 2*t^2+g 3*t^3+g 4*t^4+g 5*t^5+g 6*t^6 :=
    expand q₁ q₂ q₃ scale t
  rw [expanded, h]
  linear_combination e₀+t*e₁+t^2*e₂+t^3*e₃+t^4*e₄+t^5*e₅+t^6*e₆

theorem residual_no_rational_root (t : ℚ) :
    t^2+B*t+C ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nonsquare, _⟩ := exact_data
  intro ht
  apply nonsquare
  refine (isSquare_iff_exists_sq _).mpr ⟨2*t+B, ?_⟩
  linear_combination -4*ht

theorem hermite_intersections (t : ℚ) :
    G t = h t^2 ↔ t=0 ∨ t=1 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hK, _⟩ := exact_data
  constructor
  · intro equality
    by_contra opposite
    obtain ⟨h₀, h₁⟩ := not_or.mp opposite
    have nonzero : K*t*(t-1)^3*(t^2+B*t+C) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hK h₀)
        (pow_ne_zero 3 (sub_ne_zero.mpr h₁))) (residual_no_rational_root t)
    exact nonzero ((residual_factorization t).symm.trans (sub_eq_zero.mpr equality))
  · intro ht
    apply sub_eq_zero.mp
    rcases ht with rfl | rfl <;> simp [residual_factorization]

#print axioms interpolation_fields
#print axioms exact_data
#print axioms residual_factorization
#print axioms residual_no_rational_root
#print axioms hermite_intersections

end MagicSquares.Witness.GenusTwoInterpolation
