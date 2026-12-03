import MagicSquareResearch.Offsets

/-! A full square forces an additive triple of positive opposite-square offsets. -/

namespace MagicSquareCenter

theorem official_implies_hourglass (h : type_of% @MagicSquares.exists_magic_square_squares) :
    ∃ (e : ℕ) (x y : ℤ), 0 < e ∧ x < y ∧
      Offset e x ∧ Offset e y ∧ Offset e (x+y) := by
  obtain ⟨e,a,b,he,hinj,hd⟩ := official_iff_offsets.mp h
  have ha : Offset e |a| := hd 0
  have hb : Offset e |b| := hd 1
  have hs : Offset e |a+b| := hd 2
  have ht : Offset e |a-b| := hd 3
  have ne : |a| ≠ |b| := by
    intro eq
    exact (by decide : (0 : Fin 4) ≠ 1) (hinj (show |directions a b 0| = |directions a b 1| from eq))
  have hadd : |a|+|b| = |a+b| ∨ |a|+|b| = |a-b| := by
    rcases le_total 0 a with A | A <;> rcases le_total 0 b with B | B
    · left; rw [abs_of_nonneg A,abs_of_nonneg B,abs_of_nonneg (by omega : 0 ≤ a+b)]
    · right; rw [abs_of_nonneg A,abs_of_nonpos B,abs_of_nonneg (by omega : 0 ≤ a-b)]; ring
    · right; rw [abs_of_nonpos A,abs_of_nonneg B,abs_of_nonpos (by omega : a-b ≤ 0)]; ring
    · left; rw [abs_of_nonpos A,abs_of_nonpos B,abs_of_nonpos (by omega : a+b ≤ 0)]; ring
  have hz : Offset e (|a|+|b|) := hadd.elim (fun f => f.symm ▸ hs) (fun f => f.symm ▸ ht)
  rcases lt_or_gt_of_ne ne with hl | hl
  · exact ⟨e,|a|,|b|,he,hl,ha,hb,hz⟩
  · exact ⟨e,|b|,|a|,he,hl,hb,ha,by simpa [add_comm] using hz⟩

#print axioms official_implies_hourglass

end MagicSquareCenter
