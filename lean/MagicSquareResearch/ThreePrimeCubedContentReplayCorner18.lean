import MagicSquareResearch.ThreePrimeCubedContentCornerCertificate

/-! Kernel replay of the existing corner certificates 18 through 29. -/
namespace ThreePrimeResidual.CubedContent

def replayCorner18 : CornerRow := ⟨1000, 102, 1022, List.replicate 16 (.content ⟨1, ![false,false,false], ![true,false,false], 5, 0, 1⟩) ++ List.replicate 3 (.corner 1 true) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner18_checked : replayCorner18.checked = true := by decide +kernel

def replayCorner19 : CornerRow := ⟨1000, 122, 1002, List.replicate 4 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 1, 0⟩) ++ List.replicate 2 (.content ⟨1, ![true,false,false], ![true,false,false], 1, 2, 0⟩) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner19_checked : replayCorner19.checked = true := by decide +kernel

def replayCorner20 : CornerRow := ⟨1000, 212, 1002, List.replicate 4 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 1, 0⟩) ++ List.replicate 2 (.content ⟨2, ![true,false,false], ![true,false,false], 1, 2, 0⟩) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner20_checked : replayCorner20.checked = true := by decide +kernel

def replayCorner21 : CornerRow := ⟨1000, 212, 1022, List.replicate 4 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 1, 0⟩) ++ List.replicate 2 (.content ⟨2, ![true,false,false], ![true,false,false], 1, 2, 0⟩) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner21_checked : replayCorner21.checked = true := by decide +kernel

def replayCorner22 : CornerRow := ⟨1000, 1002, 1020, List.replicate 16 (.content ⟨2, ![false,false,false], ![true,false,true], 5, 0, 1⟩) ++ List.replicate 3 (.corner 1 false) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner22_checked : replayCorner22.checked = true := by decide +kernel

def replayCorner23 : CornerRow := ⟨1000, 1002, 1022, List.replicate 16 (.content ⟨1, ![false,false,false], ![true,false,false], 5, 0, 1⟩) ++ List.replicate 3 (.corner 1 false) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner23_checked : replayCorner23.checked = true := by decide +kernel

def replayCorner24 : CornerRow := ⟨2000, 12, 122, List.replicate 2 (.content ⟨1, ![true,false,false], ![true,false,false], 2, 1, 2⟩) ++ List.replicate 2 (.content ⟨2, ![true,true,false], ![false,false,false], 0, 2, 1⟩) ++ [(.corner 0 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner24_checked : replayCorner24.checked = true := by decide +kernel

def replayCorner25 : CornerRow := ⟨2000, 102, 120, List.replicate 2 (.corner 0 false) ++ [(.corner 1 true)] ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner25_checked : replayCorner25.checked = true := by decide +kernel

def replayCorner26 : CornerRow := ⟨2000, 102, 122, List.replicate 4 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 1⟩) ++ List.replicate 2 (.content ⟨1, ![true,false,false], ![true,false,false], 2, 0, 2⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner26_checked : replayCorner26.checked = true := by decide +kernel

def replayCorner27 : CornerRow := ⟨2000, 102, 212, List.replicate 6 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 1⟩) ++ List.replicate 2 (.content ⟨2, ![true,false,false], ![true,false,false], 2, 1, 2⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner27_checked : replayCorner27.checked = true := by decide +kernel

def replayCorner28 : CornerRow := ⟨2000, 102, 221, List.replicate 4 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 1⟩) ++ List.replicate 2 (.content ⟨3, ![true,false,false], ![true,false,false], 2, 0, 2⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner28_checked : replayCorner28.checked = true := by decide +kernel

def replayCorner29 : CornerRow := ⟨2000, 102, 1020, List.replicate 2 (.corner 0 false) ++ [(.corner 1 true)] ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner29_checked : replayCorner29.checked = true := by decide +kernel

def replayCornerBatch18 : List CornerRow := [replayCorner18, replayCorner19, replayCorner20, replayCorner21, replayCorner22, replayCorner23, replayCorner24, replayCorner25, replayCorner26, replayCorner27, replayCorner28, replayCorner29]
theorem replayCornerBatch18_checked : replayCornerBatch18.all CornerRow.checked = true := by
  simp only [replayCornerBatch18,List.all_cons,List.all_nil,replayCorner18_checked, replayCorner19_checked, replayCorner20_checked, replayCorner21_checked, replayCorner22_checked, replayCorner23_checked, replayCorner24_checked, replayCorner25_checked, replayCorner26_checked, replayCorner27_checked, replayCorner28_checked, replayCorner29_checked,Bool.and_self]

#print axioms replayCornerBatch18_checked
end ThreePrimeResidual.CubedContent
