import MagicSquareResearch.ThreePrimeCubedContentAxisCertificate

/-! Kernel replay of the existing axis certificates 42 through 53. -/
namespace ThreePrimeResidual.CubedContent

def replayAxis42 : AxisRow := ⟨20, 1, 202, List.replicate 2 (.content ⟨0, ![false,true,false], ![true,false,false], 2, 0, 2⟩) ++ [(.content ⟨2, ![false,false,false], ![true,true,false], 6, 1, 0⟩)] ++ [(.axis ⟨2, ![false,false,false], 1, 0, 2, 0, ![true,true,false], 0, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis42_checked : replayAxis42.checked = true := by decide +kernel

def replayAxis43 : AxisRow := ⟨20, 12, 200, [(.content ⟨0, ![true,false,false], ![false,false,true], 0, 1, 2⟩)] ++ List.replicate 3 (.content ⟨1, ![false,false,false], ![true,false,true], 4, 0, 2⟩) ++ List.replicate 4 (.axis ⟨3, ![false,false,false], 1, 0, 2, 0, ![true,true,false], 0, 2, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis43_checked : replayAxis43.checked = true := by decide +kernel

def replayAxis44 : AxisRow := ⟨20, 21, 200, [(.content ⟨0, ![true,false,false], ![false,false,true], 0, 1, 2⟩)] ++ List.replicate 3 (.content ⟨1, ![false,false,false], ![true,false,true], 4, 0, 2⟩) ++ List.replicate 4 (.axis ⟨2, ![false,false,false], 1, 0, 2, 0, ![true,true,false], 0, 2, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis44_checked : replayAxis44.checked = true := by decide +kernel

def replayAxis45 : AxisRow := ⟨20, 22, 100, [(.axis ⟨0, ![false,false,false], 2, 1, 0, 3, ![false,true,true], 4, 2, true, false, true⟩)] ++ List.replicate 4 (.axis ⟨3, ![false,false,false], 1, 0, 2, 2, ![true,true,false], 1, 1, false, false, false⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis45_checked : replayAxis45.checked = true := by decide +kernel

def replayAxis46 : AxisRow := ⟨20, 22, 102, [(.axis ⟨2, ![true,false,false], 0, 2, 1, 3, ![false,false,false], 0, 6, true, false, true⟩)] ++ List.replicate 4 (.axis ⟨3, ![false,false,false], 1, 0, 2, 2, ![true,true,false], 1, 1, false, false, false⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis46_checked : replayAxis46.checked = true := by decide +kernel

def replayAxis47 : AxisRow := ⟨20, 22, 122, [(.axis ⟨0, ![false,false,false], 2, 1, 0, 3, ![false,false,true], 4, 2, true, false, true⟩)] ++ List.replicate 4 (.axis ⟨3, ![false,false,false], 1, 0, 2, 2, ![true,true,false], 1, 1, false, false, false⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis47_checked : replayAxis47.checked = true := by decide +kernel

def replayAxis48 : AxisRow := ⟨20, 100, 202, List.replicate 4 (.axis ⟨0, ![false,false,false], 0, 2, 1, 4, ![false,true,false], 1, 1, false, true, false⟩) ++ [(.axis ⟨3, ![false,false,false], 0, 2, 1, 5, ![true,true,true], 4, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis48_checked : replayAxis48.checked = true := by decide +kernel

def replayAxis49 : AxisRow := ⟨20, 102, 202, List.replicate 4 (.axis ⟨0, ![false,false,false], 0, 2, 1, 4, ![false,true,true], 1, 1, false, true, false⟩) ++ [(.axis ⟨3, ![false,false,false], 0, 2, 1, 5, ![true,true,true], 4, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis49_checked : replayAxis49.checked = true := by decide +kernel

def replayAxis50 : AxisRow := ⟨20, 200, 212, [(.content ⟨0, ![false,false,false], ![true,false,false], 4, 0, 1⟩)] ++ List.replicate 2 (.content ⟨1, ![false,false,false], ![true,true,false], 4, 2, 0⟩) ++ [(.axis ⟨3, ![true,false,false], 0, 1, 2, 3, ![false,false,false], 0, 6, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis50_checked : replayAxis50.checked = true := by decide +kernel

def replayAxis51 : AxisRow := ⟨20, 200, 221, [(.content ⟨0, ![false,false,false], ![true,false,false], 4, 0, 1⟩)] ++ List.replicate 2 (.content ⟨1, ![false,false,false], ![true,true,false], 4, 2, 0⟩) ++ [(.axis ⟨2, ![true,false,false], 0, 1, 2, 3, ![false,false,false], 0, 6, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis51_checked : replayAxis51.checked = true := by decide +kernel

def replayAxis52 : AxisRow := ⟨1000, 1, 22, List.replicate 2 (.axis ⟨1, ![false,false,false], 2, 1, 0, 4, ![false,true,false], 1, 1, false, false, false⟩) ++ [(.axis ⟨2, ![false,false,false], 0, 1, 2, 5, ![true,true,false], 5, 1, false, false, false⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis52_checked : replayAxis52.checked = true := by decide +kernel

def replayAxis53 : AxisRow := ⟨1000, 2, 21, [(.axis ⟨2, ![false,false,false], 0, 1, 2, 3, ![true,true,false], 5, 1, false, false, false⟩)] ++ [(.axis ⟨3, ![false,false,false], 2, 1, 0, 2, ![true,true,false], 0, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis53_checked : replayAxis53.checked = true := by decide +kernel

def replayAxisBatch42 : List AxisRow := [replayAxis42, replayAxis43, replayAxis44, replayAxis45, replayAxis46, replayAxis47, replayAxis48, replayAxis49, replayAxis50, replayAxis51, replayAxis52, replayAxis53]
theorem replayAxisBatch42_checked : replayAxisBatch42.all AxisRow.checked = true := by
  simp only [replayAxisBatch42,List.all_cons,List.all_nil,replayAxis42_checked, replayAxis43_checked, replayAxis44_checked, replayAxis45_checked, replayAxis46_checked, replayAxis47_checked, replayAxis48_checked, replayAxis49_checked, replayAxis50_checked, replayAxis51_checked, replayAxis52_checked, replayAxis53_checked,Bool.and_self]

#print axioms replayAxisBatch42_checked
end ThreePrimeResidual.CubedContent
