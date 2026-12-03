import MagicSquareResearch.EFEExceptionalPhase
import MagicSquareResearch.ThreePrimeResidualWeights
import MagicSquareResearch.ThreePrimeResidualGrid

/-! The canonical EFE weights and the bridge from the two unordered
physical pairs. -/
namespace ThreePrimeResidual.EFEExceptional

def weights : Matrix → Fin 3 → Fin 4 → ℤ
  | .first => ![![-2,-2,-1,-2], ![-1,-1,1,1], ![-1,1,0,-1]]
  | .second => ![![-2,-2,-1,-2], ![-1,-1,1,1], ![-1,1,-1,0]]
  | .third => ![![-2,-2,-1,-2], ![-1,1,-1,1], ![-1,-1,0,1]]
  | .fourth => ![![-2,-2,-1,-2], ![-1,1,-1,1], ![-1,1,0,-1]]

def column (m : Matrix) (a b c : G) (j : Fin 4) :=
  factor a 2 (weights m 0 j) * factor b 1 (weights m 1 j) * factor c 1 (weights m 2 j)

theorem columns_eq (m : Matrix) (a b c : G) :
    column m a b c = ![w0 a b c,w1 m a b c,w2 m a b c,w3 m a b c] := by
  funext j
  fin_cases j <;> cases m
  · change (a^0 * (star a)^4) * (b^0 * (star b)^2) * (c^0 * (star c)^2) = _
    simp [w0,mul_assoc]
  · change (a^0 * (star a)^4) * (b^0 * (star b)^2) * (c^0 * (star c)^2) = _
    simp [w0,mul_assoc]
  · change (a^0 * (star a)^4) * (b^0 * (star b)^2) * (c^0 * (star c)^2) = _
    simp [w0,mul_assoc]
  · change (a^0 * (star a)^4) * (b^0 * (star b)^2) * (c^0 * (star c)^2) = _
    simp [w0,mul_assoc]
  · change (a^0 * (star a)^4) * (b^0 * (star b)^2) * (c^2 * (star c)^0) = _
    simp [w1,mul_assoc]
  · change (a^0 * (star a)^4) * (b^0 * (star b)^2) * (c^2 * (star c)^0) = _
    simp [w1,mul_assoc]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^0 * (star c)^2) = _
    simp [w1,mul_assoc]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^2 * (star c)^0) = _
    simp [w1,mul_assoc]
  · change (a^1 * (star a)^3) * (b^2 * (star b)^0) * (c^1 * (star c)^1) = _
    simp [w2,mul_assoc]
  · change (a^1 * (star a)^3) * (b^2 * (star b)^0) * (c^0 * (star c)^2) = _
    simp [w2,mul_assoc]
  · change (a^1 * (star a)^3) * (b^0 * (star b)^2) * (c^1 * (star c)^1) = _
    simp [w2,mul_assoc]
  · change (a^1 * (star a)^3) * (b^0 * (star b)^2) * (c^1 * (star c)^1) = _
    simp [w2,mul_assoc]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^0 * (star c)^2) = _
    simp [w3,mul_assoc]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^1 * (star c)^1) = _
    simp [w3,mul_assoc]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^2 * (star c)^0) = _
    simp [w3,mul_assoc]
  · change (a^0 * (star a)^4) * (b^2 * (star b)^0) * (c^0 * (star c)^2) = _
    simp [w3,mul_assoc]

private theorem physical_layout {a b c d x y : ℤ}
    (corners : SamePair |a| |b| |x| |y|) (edges : SamePair |c| |d| |x+y| |x-y|) :
    Layout a b c d := by
  have oriented {u v : ℤ} (ha : |u|=|a|) (hb : |v|=|b|)
      (hc : SamePair |c| |d| |u+v| |u-v|) : Layout a b c d := by
    rcases hc with ⟨hc,hd⟩|⟨hc,hd⟩
    · exact ⟨u,v,abs_eq_abs.mp ha,abs_eq_abs.mp hb,abs_eq_abs.mp hc,abs_eq_abs.mp hd⟩
    · refine ⟨u,-v,abs_eq_abs.mp ha,abs_eq_abs.mp (by simpa only [abs_neg] using hb),?_,?_⟩
      · exact abs_eq_abs.mp (by simpa only [sub_eq_add_neg] using hc)
      · exact abs_eq_abs.mp (by simpa only [sub_neg_eq_add] using hd)
  rcases corners with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact oriented ha.symm hb.symm edges
  · exact oriented ha.symm hb.symm (by simpa only [add_comm y x,abs_sub_comm y x] using edges)

/-- Both orders of the corner pair and of the edge pair are admitted. -/
theorem realizes_of_physical_pairs (m : Matrix) (a b c : G) {x y : ℤ}
    (corners : SamePair |offset (column m a b c 0)| |offset (column m a b c 1)| |x| |y|)
    (edges : SamePair |offset (column m a b c 2)| |offset (column m a b c 3)|
      |x+y| |x-y|) : Realizes m a b c := by
  rw [columns_eq] at corners edges
  exact physical_layout corners edges

#print axioms columns_eq
#print axioms realizes_of_physical_pairs
end ThreePrimeResidual.EFEExceptional

