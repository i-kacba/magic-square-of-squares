import MagicSquareResearch.CircleVariableSplitCriterion

/-! A nonaxial point on either sign of one quartic for the same first triangle. -/
namespace MagicSquareCircleVariableSplit
open MagicSquareCoupled

private def row (d m n : ℤ) (w : ℚ) : Prop :=
  off m n ≠ 0 ∧ 0 < w ∧ w < 1 ∧
  ((31824:ℚ)/34225*w)*ht (m:ℚ) n = 4*off (m:ℚ) n ∧
  corners (31824*w/34225) ∧ IsSquare (d*quartic 4 13 m n) ∧
  ¬ IsSquare (d*partner 4 13 m n) ∧ ¬ IsSquare (1-w^2)

theorem both_signs_nonaxial :
    (12593:ℤ)^2+31824^2=34225^2 ∧ corners (31824/34225) ∧
    ∀ d : ℤ, d=1 ∨ d= -1 → ∃ m n : ℤ, ∃ w : ℚ, IsCoprime m n ∧
      off m n ≠ 0 ∧ 0<w ∧ w<1 ∧ ((31824:ℚ)/34225*w)*ht (m:ℚ) n = 4*off (m:ℚ) n ∧
      corners (31824*w/34225) ∧ IsSquare (d*quartic 4 13 m n) ∧
      ¬ IsSquare (d*partner 4 13 m n) ∧ ¬ IsSquare (1-w^2) := by
  refine ⟨by decide +kernel,by norm_num [corners],?_⟩
  rintro d (rfl|rfl)
  · refine ⟨16,69,834405500/981641271,Int.isCoprime_iff_gcd_eq_one.mpr (by decide),?_⟩
    change row 1 16 69 (834405500/981641271)
    unfold row corners
    decide +kernel
  · refine ⟨4,5,171125/371501,Int.isCoprime_iff_gcd_eq_one.mpr (by decide),?_⟩
    change row (-1) 4 5 (171125/371501)
    unfold row corners
    decide +kernel

private theorem outside_axes (d x y : ℚ) (point :
    y^2=x*(x-d*104^2)*(x-d*185^2) ∧ y≠0 ∧
    ¬(x=d*19240 ∨ x= -(d*19240) ∨ 13*x=4*(d*19240) ∨ 4*x=13*(d*19240))) :
    ¬ AxisCurve 4 13 d := by
  intro curve
  apply point.2.2
  have H := curve x y (by convert point.1 using 1; ring) point.2.1
  norm_num [mul_assoc] at H
  exact H

/-- The arithmetic hypothesis of the uniform criterion itself fails on this triangle. -/
theorem sign_criterion_fails :
    (31824/34225:ℚ)*ht 4 13=4*off 4 13 ∧ ¬ CoversAxes 4 13 := by
  refine ⟨by norm_num [ht,off],?_⟩
  intro cert
  rcases cert 1 (by simp) (by simp) (Or.inl (by decide)) (fun _ => Or.inl (by decide)) with a|a
  · exact outside_axes 1 (19240*68/833) (19240*153*162316/833^2) (by decide +kernel) a
  · exact outside_axes (-1) (19240*32/49) (-19240*153*3024/49^2) (by decide +kernel) a

#print axioms sign_criterion_fails
#print axioms both_signs_nonaxial
end MagicSquareCircleVariableSplit
