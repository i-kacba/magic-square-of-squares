import MagicSquareResearch.ThreePrimeCubedContentCornerCertificate

/-! Kernel replay of the existing corner certificates 54 through 65. -/
namespace ThreePrimeResidual.CubedContent

def replayCorner54 : CornerRow := ⟨1000, 2, 120, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 0⟩) ++ List.replicate 4 (.content ⟨3, ![false,false,false], ![true,true,false], 5, 2, 0⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner54_checked : replayCorner54.checked = true := by decide +kernel

def replayCorner55 : CornerRow := ⟨1000, 2, 122, List.replicate 4 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 1⟩) ++ List.replicate 6 (.content ⟨3, ![false,false,false], ![true,true,false], 5, 2, 0⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner55_checked : replayCorner55.checked = true := by decide +kernel

def replayCorner56 : CornerRow := ⟨1000, 2, 1020, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 0⟩) ++ List.replicate 4 (.content ⟨3, ![false,false,false], ![true,true,false], 5, 2, 0⟩) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner56_checked : replayCorner56.checked = true := by decide +kernel

def replayCorner57 : CornerRow := ⟨1000, 2, 1022, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 0⟩) ++ List.replicate 4 (.content ⟨3, ![false,false,false], ![true,true,false], 5, 2, 0⟩) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner57_checked : replayCorner57.checked = true := by decide +kernel

def replayCorner58 : CornerRow := ⟨1000, 12, 22, List.replicate 2 (.content ⟨2, ![true,true,false], ![false,false,false], 0, 2, 2⟩) ++ [(.corner 0 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner58_checked : replayCorner58.checked = true := by decide +kernel

def replayCorner59 : CornerRow := ⟨1000, 102, 200, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 0⟩) ++ List.replicate 4 (.content ⟨1, ![false,false,false], ![true,false,true], 5, 0, 2⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner59_checked : replayCorner59.checked = true := by decide +kernel

def replayCorner60 : CornerRow := ⟨1000, 102, 202, List.replicate 2 (.content ⟨1, ![true,true,false], ![false,false,false], 0, 2, 2⟩) ++ [(.corner 0 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner60_checked : replayCorner60.checked = true := by decide +kernel

def replayCorner61 : CornerRow := ⟨1000, 102, 222, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 2⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner61_checked : replayCorner61.checked = true := by decide +kernel

def replayCorner62 : CornerRow := ⟨1000, 200, 1002, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 0⟩) ++ List.replicate 4 (.content ⟨1, ![false,false,false], ![true,true,false], 5, 2, 0⟩) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner62_checked : replayCorner62.checked = true := by decide +kernel

def replayCorner63 : CornerRow := ⟨1000, 201, 202, List.replicate 2 (.content ⟨3, ![false,true,false], ![false,true,true], 0, 2, 2⟩) ++ [(.corner 0 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner63_checked : replayCorner63.checked = true := by decide +kernel

def replayCorner64 : CornerRow := ⟨2000, 2, 120, List.replicate 6 (.content ⟨3, ![false,false,false], ![true,true,false], 4, 2, 0⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner64_checked : replayCorner64.checked = true := by decide +kernel

def replayCorner65 : CornerRow := ⟨2000, 2, 122, List.replicate 6 (.content ⟨3, ![false,false,false], ![true,true,false], 4, 2, 0⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner65_checked : replayCorner65.checked = true := by decide +kernel

def replayCornerBatch54 : List CornerRow := [replayCorner54, replayCorner55, replayCorner56, replayCorner57, replayCorner58, replayCorner59, replayCorner60, replayCorner61, replayCorner62, replayCorner63, replayCorner64, replayCorner65]
theorem replayCornerBatch54_checked : replayCornerBatch54.all CornerRow.checked = true := by
  simp only [replayCornerBatch54,List.all_cons,List.all_nil,replayCorner54_checked, replayCorner55_checked, replayCorner56_checked, replayCorner57_checked, replayCorner58_checked, replayCorner59_checked, replayCorner60_checked, replayCorner61_checked, replayCorner62_checked, replayCorner63_checked, replayCorner64_checked, replayCorner65_checked,Bool.and_self]

#print axioms replayCornerBatch54_checked
end ThreePrimeResidual.CubedContent
