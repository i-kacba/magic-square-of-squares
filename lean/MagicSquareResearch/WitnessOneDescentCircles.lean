import MagicSquareResearch.WitnessRectangle
import Mathlib.Data.Rat.Sqrt

/-! A rational two-circle construction with one edge square pair prescribed. -/

namespace MagicSquares.Witness.OneDescent

theorem circle_pair_from_three_squares {u X a b c m : ℚ}
    (ha : a^2=X) (hb : b^2=X+1) (hc : c^2=X+u^2) (hm : m^2=1-u^2)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0) :
    let x := c/b
    let y := m/b
    let z := u*b/c
    let w := m*a/c
    x^2+y^2=1 ∧ z^2+w^2=1 ∧ x*z=u ∧ y*w=m^2*a/(b*c) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · field_simp
    linear_combination hc+hm-hb
  · field_simp
    linear_combination u^2*hb+m^2*ha+X*hm-hc
  · field_simp
  · field_simp

theorem second_pair_product {u X a b c m : ℚ}
    (ha : a^2=X) (hb : b^2=X+1) (hc : c^2=X+u^2) (hm : m^2=1-u^2)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0) :
    let v := m^2*a/(b*c)
    (1-v)*(1+v)=(X^2+u^2*(3-u^2)*X+u^2)/(b*c)^2 := by
  dsimp only
  have hv : (m^2*a/(b*c))^2 = (1-u^2)^2*X/(b*c)^2 := by
    rw [div_pow, mul_pow, ha, hm]
  calc
    _ = 1-(m^2*a/(b*c))^2 := by ring
    _ = _ := by rw [hv]; field_simp; rw [hb,hc]; ring

private def edge : ℚ := 240/289
private def tangent (u x y : ℚ) : ℚ :=
  ((3*x^2+2*(1+u^2)*x+u^2)/(2*y))^2-(1+u^2)-2*x

theorem edge_square_pair (s : ℚ) :
    let u := 4*s*(1-s^2)/(1+s^2)^2
    1-u=((1-s^2-2*s)/(1+s^2))^2 ∧ 1+u=((1-s^2+2*s)/(1+s^2))^2 := by
  dsimp only
  have h : 0 < 1+s^2 := by positivity
  constructor <;> field_simp <;> ring

theorem tangent_square_roots {u x y : ℚ} (hy : y ≠ 0)
    (h : y^2=x*(x+1)*(x+u^2)) :
    tangent u x y = ((x^2-u^2)/(2*y))^2 ∧
    tangent u x y+1 = (((x+1)^2-(1-u^2))/(2*y))^2 ∧
    tangent u x y+u^2 = (((x+u^2)^2+u^2*(1-u^2))/(2*y))^2 := by
  have hd : (2*y)^2 ≠ 0 := by positivity
  unfold tangent
  refine ⟨?_,?_,?_⟩ <;> rw [div_pow,div_pow] <;> apply mul_right_cancel₀ hd <;>
    simp only [add_mul,sub_mul,div_mul_cancel₀ _ hd]
  · linear_combination -4*(1+u^2+2*x)*h
  · linear_combination -4*(u^2+2*x)*h
  · linear_combination -4*(1+2*x)*h

private def seedX : ℚ := 72/289
private def seedY : ℚ := 45144/83521
private def a : ℚ := 364/627
private def b : ℚ := 725/627
private def c : ℚ := 183604/181203
private def m : ℚ := 161/289

private def x : ℚ := c/b
private def y : ℚ := m/b
private def z : ℚ := edge*b/c
private def w : ℚ := m*a/c
private def v : ℚ := y*w

theorem forced_first_pair_certificate :
    edge = 4*(1/4)*(1-(1/4)^2)/(1+(1/4)^2)^2 ∧
    seedY^2=seedX*(seedX+1)*(seedX+edge^2) ∧ seedY ≠ 0 ∧
    tangent edge seedX seedY = 132496/393129 ∧
    a^2=tangent edge seedX seedY ∧ b^2=tangent edge seedX seedY+1 ∧
    c^2=tangent edge seedX seedY+edge^2 ∧ m^2=1-edge^2 ∧
    x^2+y^2=1 ∧ z^2+w^2=1 ∧ x*z=edge ∧ v=1478974497/9617407025 ∧
    1-edge=(7/17)^2 ∧ 1+edge=(23/17)^2 ∧
    0<edge ∧ 0<v ∧ edge+v<1 ∧ edge≠v ∧ edge≠2*v ∧ v≠2*edge := by decide +kernel

theorem second_pair_fails :
    let A := 1-edge-v
    let B := 1-edge+v
    let C := 1+edge-v
    let D := 1+edge+v
    A*B=(x-z)^2 ∧ C*D=(x+z)^2 ∧ A*C=(y-w)^2 ∧ B*D=(y+w)^2 ∧
    ¬IsSquare (1-v) ∧ ¬IsSquare (1+v) ∧
    ¬IsSquare A ∧ ¬IsSquare B ∧ ¬IsSquare C ∧ ¬IsSquare D := by decide +kernel

theorem circle_grid_lines :
    let G := Rectangle.grid edge v 1
    (∀ i j, 0<G i j) ∧ G.Injective2 ∧
    (∀ i, ∑ j, G i j=3) ∧ (∀ j, ∑ i, G i j=3) ∧
    G 0 0+G 1 1+G 2 2=3 ∧ G 0 2+G 1 1+G 2 0=3 := by
  unfold Function.Injective2
  decide +kernel

#print axioms circle_pair_from_three_squares
#print axioms second_pair_product
#print axioms edge_square_pair
#print axioms tangent_square_roots
#print axioms forced_first_pair_certificate
#print axioms second_pair_fails
#print axioms circle_grid_lines

end MagicSquares.Witness.OneDescent
