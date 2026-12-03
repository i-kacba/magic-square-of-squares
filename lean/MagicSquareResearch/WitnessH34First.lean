import MagicSquareResearch.WitnessAdmissible

/-!
# One checked H34 center above 10^15

The first center of the direct H34 scan has root
`13^3 * 17^4 * 5449721 = 1000000026367277`.
-/

namespace MagicSquares.Witness

private def firstCenter : ℕ := 1000000026367277

private def firstBlocks : List NormBlock :=
  [(⟨3, 2⟩, 6), (⟨1, 4⟩, 8), (⟨1939, 1300⟩, 2)]

private theorem firstBlocksValid : splitBlocks firstBlocks := by
  have h₁ : (⟨3, 2⟩ : GaussianInt).norm.natAbs = 13 := by decide
  have h₂ : (⟨1, 4⟩ : GaussianInt).norm.natAbs = 17 := by decide
  have h₃ : (⟨1939, 1300⟩ : GaussianInt).norm.natAbs = 5449721 := by decide
  simp only [firstBlocks, splitBlocks, blockNorm, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, h₁, h₂, h₃]
  norm_num

private theorem firstCenterNorm : blockNorm firstBlocks = firstCenter ^ 2 := by decide

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem firstSearchEmpty : hasQuartet (offsetCandidates firstBlocks) = false := by decide

/-- Every one of the four positive offsets required by the magic square
must pass the finite search at this center. -/
theorem no_quartet_at_1000000026367277 :
    ¬ NormalizedQuartet 1000000026367277 :=
  no_quartet_of_complete_scan firstBlocksValid firstCenterNorm firstSearchEmpty

theorem not_admissible_at_1000000026367277 :
    ¬ MagicSquareCenter.AdmissibleCenter 1000000026367277 :=
  not_admissible_of_no_normalized_quartet no_quartet_at_1000000026367277

#print axioms no_quartet_at_1000000026367277
#print axioms not_admissible_at_1000000026367277

end MagicSquares.Witness
