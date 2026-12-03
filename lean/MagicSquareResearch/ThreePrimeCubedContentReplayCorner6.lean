import MagicSquareResearch.ThreePrimeCubedContentCornerCertificate

/-! Kernel replay of the existing corner certificates 6 through 17. -/
namespace ThreePrimeResidual.CubedContent

def replayCorner6 : CornerRow := ⟨10, 122, 1022, List.replicate 16 (.content ⟨0, ![false,false,false], ![true,false,false], 5, 1, 0⟩) ++ [(.corner 1 true)] ++ List.replicate 3 (.corner 2 false)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner6_checked : replayCorner6.checked = true := by decide +kernel

def replayCorner7 : CornerRow := ⟨20, 21, 102, List.replicate 4 (.content ⟨2, ![false,false,false], ![true,true,false], 6, 1, 0⟩) ++ List.replicate 2 (.content ⟨3, ![true,true,false], ![false,false,false], 2, 2, 0⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner7_checked : replayCorner7.checked = true := by decide +kernel

def replayCorner8 : CornerRow := ⟨20, 21, 122, List.replicate 6 (.content ⟨2, ![false,false,false], ![true,true,false], 6, 1, 0⟩) ++ List.replicate 2 (.content ⟨3, ![true,true,false], ![false,false,false], 2, 2, 1⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner8_checked : replayCorner8.checked = true := by decide +kernel

def replayCorner9 : CornerRow := ⟨20, 102, 120, List.replicate 2 (.content ⟨1, ![false,true,false], ![true,false,true], 2, 0, 2⟩) ++ List.replicate 4 (.content ⟨2, ![false,false,false], ![true,false,true], 6, 0, 1⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner9_checked : replayCorner9.checked = true := by decide +kernel

def replayCorner10 : CornerRow := ⟨20, 102, 1020, List.replicate 2 (.content ⟨0, ![false,true,false], ![true,false,true], 2, 1, 2⟩) ++ List.replicate 6 (.content ⟨2, ![false,false,false], ![true,false,true], 6, 0, 1⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner10_checked : replayCorner10.checked = true := by decide +kernel

def replayCorner11 : CornerRow := ⟨20, 120, 122, List.replicate 2 (.content ⟨1, ![false,true,false], ![true,true,false], 2, 2, 0⟩) ++ List.replicate 4 (.content ⟨2, ![false,false,false], ![true,true,false], 6, 1, 0⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner11_checked : replayCorner11.checked = true := by decide +kernel

def replayCorner12 : CornerRow := ⟨20, 120, 1022, List.replicate 2 (.content ⟨1, ![false,true,false], ![true,true,false], 2, 2, 0⟩) ++ List.replicate 4 (.content ⟨2, ![false,false,false], ![true,true,false], 6, 1, 0⟩) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner12_checked : replayCorner12.checked = true := by decide +kernel

def replayCorner13 : CornerRow := ⟨1000, 102, 120, List.replicate 16 (.content ⟨2, ![false,false,false], ![true,false,true], 5, 0, 1⟩) ++ List.replicate 3 (.corner 1 true) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner13_checked : replayCorner13.checked = true := by decide +kernel

def replayCorner14 : CornerRow := ⟨1000, 102, 122, List.replicate 4 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 1⟩) ++ List.replicate 2 (.content ⟨1, ![true,false,false], ![true,false,false], 1, 0, 2⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner14_checked : replayCorner14.checked = true := by decide +kernel

def replayCorner15 : CornerRow := ⟨1000, 102, 212, List.replicate 6 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 1⟩) ++ List.replicate 2 (.content ⟨2, ![true,false,false], ![true,false,false], 1, 1, 2⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner15_checked : replayCorner15.checked = true := by decide +kernel

def replayCorner16 : CornerRow := ⟨1000, 102, 221, List.replicate 4 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 1⟩) ++ List.replicate 2 (.content ⟨3, ![true,false,false], ![true,false,false], 1, 0, 2⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner16_checked : replayCorner16.checked = true := by decide +kernel

def replayCorner17 : CornerRow := ⟨1000, 102, 1020, List.replicate 16 (.content ⟨2, ![false,false,false], ![true,false,true], 5, 0, 1⟩) ++ List.replicate 3 (.corner 1 true) ++ [(.corner 2 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner17_checked : replayCorner17.checked = true := by decide +kernel

def replayCornerBatch6 : List CornerRow := [replayCorner6, replayCorner7, replayCorner8, replayCorner9, replayCorner10, replayCorner11, replayCorner12, replayCorner13, replayCorner14, replayCorner15, replayCorner16, replayCorner17]
theorem replayCornerBatch6_checked : replayCornerBatch6.all CornerRow.checked = true := by
  simp only [replayCornerBatch6,List.all_cons,List.all_nil,replayCorner6_checked, replayCorner7_checked, replayCorner8_checked, replayCorner9_checked, replayCorner10_checked, replayCorner11_checked, replayCorner12_checked, replayCorner13_checked, replayCorner14_checked, replayCorner15_checked, replayCorner16_checked, replayCorner17_checked,Bool.and_self]

#print axioms replayCornerBatch6_checked
end ThreePrimeResidual.CubedContent
