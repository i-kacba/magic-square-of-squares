import MagicSquareResearch.ThreePrimeCubedContentCornerCertificate

/-! Kernel replay of the existing corner certificates 0 through 5. -/
namespace ThreePrimeResidual.CubedContent

def replayCorner0 : CornerRow := ⟨10, 21, 122, List.replicate 6 (.content ⟨2, ![false,false,false], ![true,true,false], 6, 1, 0⟩) ++ List.replicate 2 (.content ⟨3, ![true,true,false], ![false,false,false], 1, 2, 1⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner0_checked : replayCorner0.checked = true := by decide +kernel

def replayCorner1 : CornerRow := ⟨10, 102, 122, List.replicate 16 (.content ⟨0, ![false,false,false], ![true,false,false], 5, 0, 1⟩) ++ List.replicate 3 (.corner 1 true) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner1_checked : replayCorner1.checked = true := by decide +kernel

def replayCorner2 : CornerRow := ⟨10, 102, 1020, List.replicate 2 (.content ⟨0, ![false,true,false], ![true,false,true], 1, 1, 2⟩) ++ List.replicate 6 (.content ⟨2, ![false,false,false], ![true,false,true], 6, 0, 1⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner2_checked : replayCorner2.checked = true := by decide +kernel

def replayCorner3 : CornerRow := ⟨10, 102, 1022, List.replicate 16 (.content ⟨1, ![false,false,false], ![true,false,false], 5, 0, 1⟩) ++ List.replicate 3 (.corner 1 true) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner3_checked : replayCorner3.checked = true := by decide +kernel

def replayCorner4 : CornerRow := ⟨10, 120, 122, List.replicate 16 (.content ⟨0, ![false,false,false], ![true,false,false], 5, 0, 1⟩) ++ List.replicate 3 (.corner 1 true) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner4_checked : replayCorner4.checked = true := by decide +kernel

def replayCorner5 : CornerRow := ⟨10, 120, 1022, List.replicate 16 (.content ⟨1, ![false,false,false], ![true,false,false], 5, 0, 1⟩) ++ List.replicate 3 (.corner 1 true) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner5_checked : replayCorner5.checked = true := by decide +kernel

def replayCornerBatch0 : List CornerRow := [replayCorner0, replayCorner1, replayCorner2, replayCorner3, replayCorner4, replayCorner5]
theorem replayCornerBatch0_checked : replayCornerBatch0.all CornerRow.checked = true := by
  simp only [replayCornerBatch0,List.all_cons,List.all_nil,replayCorner0_checked, replayCorner1_checked, replayCorner2_checked, replayCorner3_checked, replayCorner4_checked, replayCorner5_checked,Bool.and_self]

#print axioms replayCornerBatch0_checked
end ThreePrimeResidual.CubedContent
