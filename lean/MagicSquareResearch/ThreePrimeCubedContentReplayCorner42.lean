import MagicSquareResearch.ThreePrimeCubedContentCornerCertificate

/-! Kernel replay of the existing corner certificates 42 through 53. -/
namespace ThreePrimeResidual.CubedContent

def replayCorner42 : CornerRow := ⟨10, 102, 222, List.replicate 4 (.content ⟨0, ![false,false,false], ![true,false,false], 5, 0, 2⟩) ++ List.replicate 2 (.content ⟨2, ![false,false,false], ![true,false,false], 6, 0, 0⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner42_checked : replayCorner42.checked = true := by decide +kernel

def replayCorner43 : CornerRow := ⟨10, 120, 222, List.replicate 6 (.content ⟨0, ![false,false,false], ![true,false,false], 5, 0, 2⟩) ++ List.replicate 4 (.content ⟨2, ![false,false,false], ![true,true,false], 6, 1, 0⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner43_checked : replayCorner43.checked = true := by decide +kernel

def replayCorner44 : CornerRow := ⟨10, 122, 200, List.replicate 4 (.content ⟨0, ![false,false,false], ![true,false,false], 5, 1, 0⟩) ++ List.replicate 6 (.content ⟨1, ![false,false,false], ![true,false,true], 5, 0, 2⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner44_checked : replayCorner44.checked = true := by decide +kernel

def replayCorner45 : CornerRow := ⟨20, 2, 120, List.replicate 6 (.content ⟨3, ![false,false,false], ![true,true,false], 4, 2, 0⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner45_checked : replayCorner45.checked = true := by decide +kernel

def replayCorner46 : CornerRow := ⟨20, 2, 122, List.replicate 6 (.content ⟨3, ![false,false,false], ![true,true,false], 4, 2, 0⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner46_checked : replayCorner46.checked = true := by decide +kernel

def replayCorner47 : CornerRow := ⟨20, 20, 102, List.replicate 2 (.content ⟨2, ![false,false,false], ![true,true,false], 6, 2, 0⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner47_checked : replayCorner47.checked = true := by decide +kernel

def replayCorner48 : CornerRow := ⟨20, 20, 122, List.replicate 2 (.content ⟨2, ![false,false,false], ![true,true,false], 6, 2, 0⟩) ++ [(.corner 2 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner48_checked : replayCorner48.checked = true := by decide +kernel

def replayCorner49 : CornerRow := ⟨20, 102, 200, List.replicate 6 (.content ⟨1, ![false,false,false], ![true,false,true], 4, 0, 2⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner49_checked : replayCorner49.checked = true := by decide +kernel

def replayCorner50 : CornerRow := ⟨20, 102, 222, List.replicate 6 (.content ⟨0, ![false,false,false], ![true,false,false], 4, 0, 2⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner50_checked : replayCorner50.checked = true := by decide +kernel

def replayCorner51 : CornerRow := ⟨20, 120, 222, List.replicate 6 (.content ⟨0, ![false,false,false], ![true,false,false], 4, 0, 2⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner51_checked : replayCorner51.checked = true := by decide +kernel

def replayCorner52 : CornerRow := ⟨20, 122, 200, List.replicate 6 (.content ⟨1, ![false,false,false], ![true,false,true], 4, 0, 2⟩) ++ [(.corner 1 true)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner52_checked : replayCorner52.checked = true := by decide +kernel

def replayCorner53 : CornerRow := ⟨1000, 1, 202, List.replicate 4 (.content ⟨1, ![true,true,false], ![false,false,false], 0, 1, 2⟩) ++ List.replicate 2 (.content ⟨3, ![false,false,false], ![true,true,false], 5, 2, 0⟩) ++ [(.corner 0 false)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayCorner53_checked : replayCorner53.checked = true := by decide +kernel

def replayCornerBatch42 : List CornerRow := [replayCorner42, replayCorner43, replayCorner44, replayCorner45, replayCorner46, replayCorner47, replayCorner48, replayCorner49, replayCorner50, replayCorner51, replayCorner52, replayCorner53]
theorem replayCornerBatch42_checked : replayCornerBatch42.all CornerRow.checked = true := by
  simp only [replayCornerBatch42,List.all_cons,List.all_nil,replayCorner42_checked, replayCorner43_checked, replayCorner44_checked, replayCorner45_checked, replayCorner46_checked, replayCorner47_checked, replayCorner48_checked, replayCorner49_checked, replayCorner50_checked, replayCorner51_checked, replayCorner52_checked, replayCorner53_checked,Bool.and_self]

#print axioms replayCornerBatch42_checked
end ThreePrimeResidual.CubedContent
