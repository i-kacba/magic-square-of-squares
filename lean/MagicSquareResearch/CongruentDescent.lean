import Mathlib

/-! Arithmetic controls for the congruent-number descent of the four offsets. -/

namespace MagicSquareCongruentDescent

def Congruent (d : ℚ) : Prop :=
  ∃ l m h : ℚ, 0 < l ∧ 0 < m ∧ 0 < h ∧ l^2 + m^2 = h^2 ∧ l*m = 2*d

/-- All four additive offsets can be congruent when the hypotenuses may vary. -/
theorem independent_congruent_offsets :
    Congruent 13 ∧ Congruent 7 ∧ Congruent (13+7) ∧ Congruent (13-7) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨323/30, 780/323, 106921/9690, by norm_num⟩
  · exact ⟨24/5, 35/12, 337/60, by norm_num⟩
  · exact ⟨3, 40/3, 41/3, by norm_num⟩
  · exact ⟨3, 4, 5, by norm_num⟩

/-- A marked triangle with legs `2*u,2*v` and hypotenuse `2*e` gives
the indicated point on the congruent-number curve. -/
theorem triangle_point_coordinates {e u v : ℚ} (h : u^2+v^2 = e^2) :
    let d := 2*u*v
    let x := 2*u*(e+u)
    let y := 2*u*x
    y^2 = x*(x-d)*(x+d) ∧ x^2+d^2 = 2*e*y ∧
    x-d = 2*u*(e+u-v) ∧ x+d = 2*u*(e+u+v) := by
  dsimp
  constructor
  · linear_combination ((2*u)^2 * (2*u*(e+u))) * h
  constructor
  · linear_combination (2*u)^2 * h
  constructor <;> ring

/-- Explicit square factors of the three Kummer coordinates in the Euclidean parameters. -/
theorem euclid_kummer_coordinates (m n : ℚ) :
    let u := m^2-n^2
    let v := 2*m*n
    let e := m^2+n^2
    let d := 2*u*v
    let x := 2*u*(e+u)
    x-d = m*(m+n)*(2*(m-n))^2 ∧
    x = (m^2-n^2)*(2*m)^2 ∧
    x+d = m*(m-n)*(2*(m+n))^2 := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- Multiplying `M+i` by the four indicated Gaussian factors gives
four representations of a common hypotenuse as a sum of two squares. -/
theorem shared_hypotenuse_family (M : ℤ) :
    let e := 65*(M^2+1)
    (8*M-1)^2+(M+8)^2 = e ∧ (8*M+1)^2+(8-M)^2 = e ∧
    (4*M-7)^2+(7*M+4)^2 = e ∧ (4*M+7)^2+(4-7*M)^2 = e := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

/-- The two pairs centered at `65²` give different marked Kummer triples. -/
theorem shared_center_kummer65 :
    (47 : ℚ)^2 = 65^2-2016 ∧ (79 : ℚ)^2 = 65^2+2016 ∧
    (35 : ℚ)^2 = 65^2-3000 ∧ (85 : ℚ)^2 = 65^2+3000 ∧
    (16128 : ℚ)-2016 = 2*84^2 ∧ (16128 : ℚ) = 7*48^2 ∧
    (16128 : ℚ)+2016 = 14*36^2 ∧
    (15000 : ℚ)-3000 = 30*20^2 ∧ (15000 : ℚ) = 6*50^2 ∧
    (15000 : ℚ)+3000 = 5*60^2 := by norm_num

/-- The tangent expression for the doubled x-coordinate is the square
of half the triangle hypotenuse. -/
theorem doubling_hypotenuse_square {x d y : ℚ} (hy : y ≠ 0)
    (h : y^2 = x*(x^2-d^2)) :
    ((3*x^2-d^2)/(2*y))^2 - 2*x = (x^2+d^2)^2/(4*y^2) := by
  have hnum : (3*x^2-d^2)^2 - 8*x*y^2 = (x^2+d^2)^2 := by
    linear_combination -8*x*h
  calc
    _ = ((3*x^2-d^2)^2 - 8*x*y^2)/(4*y^2) := by
      field_simp [hy]
      ring
    _ = _ := by rw [hnum]

#print axioms doubling_hypotenuse_square
#print axioms shared_center_kummer65
#print axioms independent_congruent_offsets
#print axioms triangle_point_coordinates
#print axioms euclid_kummer_coordinates
#print axioms shared_hypotenuse_family

end MagicSquareCongruentDescent
