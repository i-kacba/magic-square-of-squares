import MagicSquareResearch.Circle34225OtherRow1
import MagicSquareResearch.Circle34225OtherRow7
import MagicSquareResearch.Circle34225OtherRow17
import MagicSquareResearch.Circle34225OtherRow119
import MagicSquareResearch.Circle34225OtherRow233
import MagicSquareResearch.Circle34225OtherRow1631
import MagicSquareResearch.Circle34225OtherRow3961
import MagicSquareResearch.Circle34225OtherRow27727

/-! The two possible positive squareclass rows of a simultaneous nonbranch lift. -/
namespace Circle34225Other
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem positive_classes {d k l : ℕ} {m n : ℤ} (dd : d∈magnitudes)
    (sk : Squarefree k) (sl : Squarefree l) (kd : k∣d*10545) (ld : l∣d*130240)
    (cp : IsCoprime m n) (r : Row d k l m n) :
    (d=1 ∧ k=1 ∧ l=1) ∨ (d=27727 ∧ k=43105 ∧ l=2035) := by
  obtain ⟨K,L⟩ := membership dd sk sl kd ld
  have H := ok cp r
  have S : short d k l=true := by
    simp only [magnitudes,List.mem_cons,List.not_mem_nil,or_false] at dd
    rcases dd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact row1 k K l L H
    · exact row7 k K l L H
    · exact row17 k K l L H
    · exact row119 k K l L H
    · exact row233 k K l L H
    · exact row1631 k K l L H
    · exact row3961 k K l L H
    · exact row27727 k K l L H
  simp only [short,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at S
  rcases S with ⟨⟨a,b⟩,c⟩|⟨⟨a,b⟩,c|c⟩
  · exact Or.inl ⟨a,b,c⟩
  · exact Or.inr ⟨a,b,c⟩
  · subst d; subst k; subst l
    have H := local_pass cp (row_forms r) (p:=37) (e:=2) (by decide) (by decide)
    exact False.elim ((by decide +kernel : ¬localPass 1369 (forms 27727 43105 25630)=true) H)

end Circle34225Other
