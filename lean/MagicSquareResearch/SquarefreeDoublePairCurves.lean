import MagicSquareResearch.SquarefreeDoublePairLayouts

/-! Exact rational curve inputs for the two unmixed placements. -/
namespace MagicSquareCenter.SquarefreeDoublePair

/-- Only the abscissae of the five torsion points of the corner model are needed. -/
def CornerCurvePoints : Prop :=
  ∀ X Y : ℚ, Y^2=X^3+8*X^2+16*X+16 → X=0 ∨ X= -4

/-- Only the abscissa of the nonidentity torsion point of the edge model is needed. -/
def EdgeCurvePoints : Prop :=
  ∀ X Y : ℚ, Y^2=X^3-17*X^2+64*X → X=0

theorem corner_curve_point {r t q : ℚ} (C : CircleTest r t)
    (Q : q^2=1-4*r^2*(1-r^2)^2) :
    let X := -4*r^2
    let Y := 4*q
    Y^2=X^3+8*X^2+16*X+16 ∧ -4<X ∧ X<0 := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · linear_combination 16*Q
  · nlinarith only [C.2.2,sq_pos_of_ne_zero C.2.1]
  · nlinarith only [sq_pos_of_ne_zero C.1]

theorem edge_curve_point {r t q : ℚ} (C : CircleTest r t)
    (Q : q^2=16*r^4-15*r^2+3) :
    let X := 16*t^2
    let Y := 16*t*q
    Y^2=X^3-17*X^2+64*X ∧ 0<X := by
  dsimp only
  refine ⟨?_,mul_pos (by decide) (sq_pos_of_ne_zero C.2.1)⟩
  have H := C.2.2
  rw [show r^2=1-t^2 by linarith only [H],show r^4=(r^2)^2 by ring] at Q
  rw [show r^2=1-t^2 by linarith only [H]] at Q
  linear_combination 256*t^2*Q

/-- The two rational point classifications leave just the four mixed tests. -/
theorem mixed_of_curve_points (corners : CornerCurvePoints) (edges : EdgeCurvePoints)
    {a b : ℚ} {i j : Fin 4} (N : i≠j) (H : LayoutTest a b i j) :
    ((i.val < 2) ∧ (2 ≤ j.val)) ∨ ((j.val < 2) ∧ (2 ≤ i.val)) := by
  have noCorners : ¬LayoutTest a b 0 1 := by
    rintro ⟨r,t,C,Q⟩
    obtain ⟨q,h⟩ := Q.exists_sq
    obtain ⟨E,L,R⟩ := corner_curve_point C h.symm
    rcases corners _ _ E with h|h <;> linarith only [h,L,R]
  have noEdges : ¬LayoutTest a b 2 3 := by
    rintro ⟨r,t,C,Q⟩
    obtain ⟨q,h⟩ := Q.exists_sq
    obtain ⟨E,L⟩ := edge_curve_point C h.symm
    exact (ne_of_gt L) (edges _ _ E)
  fin_cases i <;> fin_cases j
  all_goals first | contradiction | decide

#print axioms corner_curve_point
#print axioms edge_curve_point
#print axioms mixed_of_curve_points
end MagicSquareCenter.SquarefreeDoublePair
