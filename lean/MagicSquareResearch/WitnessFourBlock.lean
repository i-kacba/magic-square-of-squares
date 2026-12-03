import MagicSquareResearch.WitnessAdmissible

/-! The first four-block center in family A is certified by exhaustive
Gaussian enumeration and a kernel-computed finite search. -/

namespace MagicSquares.Witness

private def firstCenter : ℕ := 1104569400928537

private def firstBlocks : List NormBlock :=
  [(⟨15, 28⟩, 4), (⟨23, 22⟩, 2), (⟨11, 30⟩, 2), (⟨5, 32⟩, 2)]

private theorem firstBlocksValid : splitBlocks firstBlocks := by
  have ha : (⟨15, 28⟩ : GaussianInt).norm.natAbs = 1009 := by decide
  have hb : (⟨23, 22⟩ : GaussianInt).norm.natAbs = 1013 := by decide
  have hc : (⟨11, 30⟩ : GaussianInt).norm.natAbs = 1021 := by decide
  have hd : (⟨5, 32⟩ : GaussianInt).norm.natAbs = 1049 := by decide
  simp only [firstBlocks, splitBlocks, blockNorm, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, ha, hb, hc, hd]
  norm_num

private theorem firstCenterNorm : blockNorm firstBlocks = firstCenter ^ 2 := by decide

private def hasHourglass (ds : List ℕ) : Bool :=
  ds.any fun a => ds.any fun b => decide (0 < a) && decide (a < b) && ds.contains (a + b)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem firstHourglassEmpty : hasHourglass (offsetCandidates firstBlocks) = false := by
  decide

theorem no_hourglass_at_1104569400928537 :
    ¬ ∃ a b : ℕ, 0 < a ∧ a < b ∧
      IsOppositeOffset 1104569400928537 a ∧ IsOppositeOffset 1104569400928537 b ∧
      IsOppositeOffset 1104569400928537 (a + b) := by
  rintro ⟨a, b, ha, hab, hA, hB, hS⟩
  have mem_offset {d : ℕ} (h : IsOppositeOffset firstCenter d) :
      d ∈ offsetCandidates firstBlocks :=
    offset_mem_candidates firstBlocksValid firstCenterNorm h
  have found : hasHourglass (offsetCandidates firstBlocks) = true := by
    simp only [hasHourglass, List.any_eq_true]
    exact ⟨a, mem_offset hA, b, mem_offset hB, by simp [ha, hab, mem_offset hS]⟩
  rw [firstHourglassEmpty] at found
  contradiction

theorem not_admissible_at_1104569400928537 :
    ¬ MagicSquareCenter.AdmissibleCenter 1104569400928537 := by
  apply not_admissible_of_no_normalized_quartet
  rintro ⟨a, b, ha, hab, _, hA, hB, hS, _⟩
  exact no_hourglass_at_1104569400928537 ⟨a, b, ha, hab, hA, hB, hS⟩

#print axioms no_hourglass_at_1104569400928537
#print axioms not_admissible_at_1104569400928537

end MagicSquares.Witness
