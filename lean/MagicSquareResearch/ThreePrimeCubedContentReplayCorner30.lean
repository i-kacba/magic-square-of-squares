import MagicSquareResearch.ThreePrimeCubedContentCornerCertificate

/-! Kernel replay of the existing corner certificates 30 through 41. -/
namespace ThreePrimeResidual.CubedContent

def replayCorner30 : CornerRow := ⟨2000, 102, 1022, List.replicate 2 (.corner 0 false) ++ [(.corner 1 true)] ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner30_checked : replayCorner30.checked = true := by decide +kernel

def replayCorner31 : CornerRow := ⟨2000, 122, 1002, List.replicate 4 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 1, 0⟩) ++ List.replicate 2 (.content ⟨1, ![true,false,false], ![true,false,false], 2, 2, 0⟩) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner31_checked : replayCorner31.checked = true := by decide +kernel

def replayCorner32 : CornerRow := ⟨2000, 201, 212, List.replicate 2 (.content ⟨2, ![true,false,false], ![true,false,false], 2, 1, 2⟩) ++ List.replicate 2 (.content ⟨3, ![false,true,false], ![false,true,true], 0, 2, 1⟩) ++ [(.corner 0 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner32_checked : replayCorner32.checked = true := by decide +kernel

def replayCorner33 : CornerRow := ⟨2000, 212, 1002, List.replicate 4 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 1, 0⟩) ++ List.replicate 2 (.content ⟨2, ![true,false,false], ![true,false,false], 2, 2, 0⟩) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner33_checked : replayCorner33.checked = true := by decide +kernel

def replayCorner34 : CornerRow := ⟨2000, 212, 1022, List.replicate 4 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 1, 0⟩) ++ List.replicate 2 (.content ⟨2, ![true,false,false], ![true,false,false], 2, 2, 0⟩) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner34_checked : replayCorner34.checked = true := by decide +kernel

def replayCorner35 : CornerRow := ⟨2000, 1002, 1020, List.replicate 2 (.corner 0 false) ++ [(.corner 1 false)] ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner35_checked : replayCorner35.checked = true := by decide +kernel

def replayCorner36 : CornerRow := ⟨2000, 1002, 1022, List.replicate 2 (.corner 0 false) ++ [(.corner 1 false)] ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner36_checked : replayCorner36.checked = true := by decide +kernel

def replayCorner37 : CornerRow := ⟨10, 2, 120, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 5, 0, 0⟩) ++ List.replicate 4 (.content ⟨3, ![false,false,false], ![true,true,false], 5, 2, 0⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner37_checked : replayCorner37.checked = true := by decide +kernel

def replayCorner38 : CornerRow := ⟨10, 2, 122, List.replicate 4 (.content ⟨0, ![false,false,false], ![true,false,false], 5, 0, 1⟩) ++ List.replicate 6 (.content ⟨3, ![false,false,false], ![true,true,false], 5, 2, 0⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner38_checked : replayCorner38.checked = true := by decide +kernel

def replayCorner39 : CornerRow := ⟨10, 20, 102, List.replicate 2 (.content ⟨2, ![false,false,false], ![true,true,false], 6, 2, 0⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner39_checked : replayCorner39.checked = true := by decide +kernel

def replayCorner40 : CornerRow := ⟨10, 20, 122, List.replicate 2 (.content ⟨2, ![false,false,false], ![true,true,false], 6, 2, 0⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner40_checked : replayCorner40.checked = true := by decide +kernel

def replayCorner41 : CornerRow := ⟨10, 102, 200, List.replicate 4 (.content ⟨1, ![false,false,false], ![true,false,true], 5, 0, 2⟩) ++ List.replicate 2 (.content ⟨2, ![false,false,false], ![true,false,false], 6, 0, 0⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner41_checked : replayCorner41.checked = true := by decide +kernel

def replayCornerBatch30 : List CornerRow := [replayCorner30, replayCorner31, replayCorner32, replayCorner33, replayCorner34, replayCorner35, replayCorner36, replayCorner37, replayCorner38, replayCorner39, replayCorner40, replayCorner41]
theorem replayCornerBatch30_checked : replayCornerBatch30.all CornerRow.checked = true := by
  simp only [replayCornerBatch30,List.all_cons,List.all_nil,replayCorner30_checked, replayCorner31_checked, replayCorner32_checked, replayCorner33_checked, replayCorner34_checked, replayCorner35_checked, replayCorner36_checked, replayCorner37_checked, replayCorner38_checked, replayCorner39_checked, replayCorner40_checked, replayCorner41_checked,Bool.and_self]

#print axioms replayCornerBatch30_checked
end ThreePrimeResidual.CubedContent
