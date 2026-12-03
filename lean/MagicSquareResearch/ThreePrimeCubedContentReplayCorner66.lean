import MagicSquareResearch.ThreePrimeCubedContentCornerCertificate

/-! Kernel replay of the existing corner certificates 66 through 73. -/
namespace ThreePrimeResidual.CubedContent

def replayCorner66 : CornerRow := ⟨2000, 2, 1020, List.replicate 6 (.content ⟨3, ![false,false,false], ![true,true,false], 4, 2, 0⟩) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner66_checked : replayCorner66.checked = true := by decide +kernel

def replayCorner67 : CornerRow := ⟨2000, 2, 1022, List.replicate 6 (.content ⟨3, ![false,false,false], ![true,true,false], 4, 2, 0⟩) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner67_checked : replayCorner67.checked = true := by decide +kernel

def replayCorner68 : CornerRow := ⟨2000, 12, 22, List.replicate 2 (.content ⟨2, ![true,true,false], ![false,false,false], 0, 2, 2⟩) ++ [(.corner 0 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner68_checked : replayCorner68.checked = true := by decide +kernel

def replayCorner69 : CornerRow := ⟨2000, 102, 200, List.replicate 6 (.content ⟨1, ![false,false,false], ![true,false,true], 4, 0, 2⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner69_checked : replayCorner69.checked = true := by decide +kernel

def replayCorner70 : CornerRow := ⟨2000, 102, 202, List.replicate 2 (.content ⟨1, ![true,true,false], ![false,false,false], 0, 2, 2⟩) ++ [(.corner 0 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner70_checked : replayCorner70.checked = true := by decide +kernel

def replayCorner71 : CornerRow := ⟨2000, 102, 222, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 2⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner71_checked : replayCorner71.checked = true := by decide +kernel

def replayCorner72 : CornerRow := ⟨2000, 200, 1002, List.replicate 6 (.content ⟨1, ![false,false,false], ![true,true,false], 4, 2, 0⟩) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner72_checked : replayCorner72.checked = true := by decide +kernel

def replayCorner73 : CornerRow := ⟨2000, 201, 202, List.replicate 2 (.content ⟨3, ![false,true,false], ![false,true,true], 0, 2, 2⟩) ++ [(.corner 0 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner73_checked : replayCorner73.checked = true := by decide +kernel

def replayCornerBatch66 : List CornerRow := [replayCorner66, replayCorner67, replayCorner68, replayCorner69, replayCorner70, replayCorner71, replayCorner72, replayCorner73]
theorem replayCornerBatch66_checked : replayCornerBatch66.all CornerRow.checked = true := by
  simp only [replayCornerBatch66,List.all_cons,List.all_nil,replayCorner66_checked, replayCorner67_checked, replayCorner68_checked, replayCorner69_checked, replayCorner70_checked, replayCorner71_checked, replayCorner72_checked, replayCorner73_checked,Bool.and_self]

#print axioms replayCornerBatch66_checked
end ThreePrimeResidual.CubedContent
