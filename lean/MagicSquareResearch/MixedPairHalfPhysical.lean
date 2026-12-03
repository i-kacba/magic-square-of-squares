import MagicSquareResearch.MixedPairHalfQuotients
import MagicSquareResearch.SquarefreeDoublePairMixed

/-! The half-angle octic for each actual mixed layout of the doubled pair. -/

namespace MagicSquareCenter.MixedPairHalf

open ThreePrimeResidual ThreePrimeResidual.Physical
open SquarefreeDoublePair

/-- Each corner/edge placement in the balanced physical layout yields the
same octic with the additional half-angle square. -/
theorem balanced_layout_mixed_curve {e : ℕ} {a b : ℤ} (he : 0<e)
    (w : Fin 4 → GaussianInt) (norm : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions a b j|)
    {i j : Fin 4} (mixed : (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val))
    (layout : BalancedLayoutTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) i j) :
    ∃ u y s : ℚ, u≠0 ∧ u^2≠1 ∧ y^2=mixedOctic u ∧ s^2=1+u^2 := by
  let x := (a:ℚ)/(e:ℚ)^2
  let y := (b:ℚ)/(e:ℚ)^2
  have lift {A B : ℚ} {k l : Fin 4} (T : PositiveMixedTest A B)
      (corner : |A|=|(directions a b k:ℚ)/(e:ℚ)^2|)
      (edge : |A+B|=|(directions a b l:ℚ)/(e:ℚ)^2|) :
      ∃ u y s : ℚ, u≠0 ∧ u^2≠1 ∧ y^2=mixedOctic u ∧ s^2=1+u^2 := by
    obtain ⟨P,_,square⟩ := T
    have circ : CircleTest P.r P.t := ⟨P.rne,P.tne,P.circle⟩
    obtain ⟨u,v,s,_,rest⟩ :=
      physical_mixed_positive_curve he w norm fit corner edge circ P.high square
    exact ⟨u,v,s,rest⟩
  have sum : (directions a b 2:ℚ)/(e:ℚ)^2=x+y := by
    simp [directions,x,y,add_div]
  have diff : (directions a b 3:ℚ)/(e:ℚ)^2=x-y := by
    simp [directions,x,y,sub_div]
  have lift02 (T : PositiveMixedTest x y) :=
    lift (k:=0) (l:=2) T rfl (by rw [sum])
  have lift03 (T : PositiveMixedTest x (-y)) :=
    lift (k:=0) (l:=3) T rfl (by rw [diff,sub_eq_add_neg])
  have lift12 (T : PositiveMixedTest y x) :=
    lift (k:=1) (l:=2) T rfl (by rw [sum,add_comm])
  have lift13 (T : PositiveMixedTest y (-x)) :=
    lift (k:=1) (l:=3) T rfl (by rw [diff,show y + -x = -(x-y) by ring,abs_neg])
  fin_cases i <;> fin_cases j
  all_goals first
    | exact lift02 layout
    | exact lift03 layout
    | exact lift12 layout
    | exact lift13 layout
    | exact False.elim ((by decide : ¬ _) mixed)

#print axioms balanced_layout_mixed_curve

end MagicSquareCenter.MixedPairHalf
