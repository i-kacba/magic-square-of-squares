import MagicSquareResearch.ThreePrimeCubedContentAxisCertificate

/-! Kernel replay of the existing axis certificates 30 through 41. -/
namespace ThreePrimeResidual.CubedContent

def replayAxis30 : AxisRow := ⟨10, 1, 202, [(.axis ⟨0, ![false,false,false], 0, 2, 1, 4, ![false,true,true], 1, 1, true, true, false⟩)] ++ [(.axis ⟨1, ![false,false,false], 0, 1, 2, 5, ![true,true,true], 5, 1, true, true, false⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis30_checked : replayAxis30.checked = true := by decide +kernel

def replayAxis31 : AxisRow := ⟨10, 2, 201, List.replicate 2 (.axis ⟨1, ![false,false,false], 0, 1, 2, 3, ![true,true,true], 5, 1, true, true, false⟩) ++ [(.axis ⟨3, ![false,false,false], 1, 0, 2, 2, ![true,true,false], 0, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis31_checked : replayAxis31.checked = true := by decide +kernel

def replayAxis32 : AxisRow := ⟨10, 12, 200, List.replicate 2 (.content ⟨0, ![true,false,false], ![false,false,true], 0, 1, 2⟩) ++ List.replicate 3 (.content ⟨1, ![false,false,false], ![true,false,true], 5, 0, 2⟩) ++ List.replicate 5 (.axis ⟨3, ![false,false,false], 1, 0, 2, 0, ![true,true,false], 0, 2, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis32_checked : replayAxis32.checked = true := by decide +kernel

def replayAxis33 : AxisRow := ⟨10, 21, 200, List.replicate 2 (.content ⟨0, ![true,false,false], ![false,false,true], 0, 1, 2⟩) ++ List.replicate 3 (.content ⟨1, ![false,false,false], ![true,false,true], 5, 0, 2⟩) ++ List.replicate 5 (.axis ⟨2, ![false,false,false], 1, 0, 2, 0, ![true,true,false], 0, 2, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis33_checked : replayAxis33.checked = true := by decide +kernel

def replayAxis34 : AxisRow := ⟨10, 22, 100, [(.axis ⟨0, ![false,false,false], 1, 2, 0, 3, ![false,true,false], 5, 1, false, false, false⟩)] ++ List.replicate 2 (.axis ⟨3, ![false,false,false], 1, 0, 2, 2, ![true,true,false], 1, 1, false, false, false⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis34_checked : replayAxis34.checked = true := by decide +kernel

def replayAxis35 : AxisRow := ⟨10, 22, 102, [(.axis ⟨2, ![true,false,false], 0, 2, 1, 3, ![false,false,false], 0, 6, true, false, true⟩)] ++ List.replicate 4 (.axis ⟨3, ![false,false,false], 1, 0, 2, 2, ![true,true,false], 1, 1, false, false, false⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis35_checked : replayAxis35.checked = true := by decide +kernel

def replayAxis36 : AxisRow := ⟨10, 22, 122, [(.axis ⟨0, ![false,false,false], 1, 2, 0, 3, ![false,false,false], 5, 1, false, false, false⟩)] ++ List.replicate 2 (.axis ⟨3, ![false,false,false], 1, 0, 2, 2, ![true,true,false], 1, 1, false, false, false⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis36_checked : replayAxis36.checked = true := by decide +kernel

def replayAxis37 : AxisRow := ⟨10, 100, 202, List.replicate 2 (.axis ⟨0, ![false,false,false], 0, 2, 1, 4, ![false,true,false], 1, 1, false, true, false⟩) ++ [(.axis ⟨3, ![false,false,false], 2, 0, 1, 5, ![true,true,false], 5, 1, false, false, false⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis37_checked : replayAxis37.checked = true := by decide +kernel

def replayAxis38 : AxisRow := ⟨10, 102, 202, List.replicate 2 (.axis ⟨0, ![false,false,false], 0, 2, 1, 4, ![false,true,true], 1, 1, false, true, false⟩) ++ [(.axis ⟨3, ![false,false,false], 2, 0, 1, 5, ![true,true,false], 5, 1, false, false, false⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis38_checked : replayAxis38.checked = true := by decide +kernel

def replayAxis39 : AxisRow := ⟨10, 200, 212, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 5, 0, 1⟩) ++ List.replicate 2 (.content ⟨1, ![false,false,false], ![true,true,false], 5, 2, 0⟩) ++ [(.axis ⟨3, ![true,false,false], 0, 1, 2, 3, ![false,false,false], 0, 6, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis39_checked : replayAxis39.checked = true := by decide +kernel

def replayAxis40 : AxisRow := ⟨10, 200, 221, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 5, 0, 1⟩) ++ List.replicate 2 (.content ⟨1, ![false,false,false], ![true,true,false], 5, 2, 0⟩) ++ [(.axis ⟨2, ![true,false,false], 0, 1, 2, 3, ![false,false,false], 0, 6, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis40_checked : replayAxis40.checked = true := by decide +kernel

def replayAxis41 : AxisRow := ⟨10, 201, 202, [(.axis ⟨0, ![false,false,false], 0, 2, 1, 4, ![false,true,false], 1, 1, true, true, false⟩)] ++ [(.axis ⟨1, ![false,false,false], 0, 1, 2, 5, ![true,true,true], 5, 1, true, true, false⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis41_checked : replayAxis41.checked = true := by decide +kernel

def replayAxisBatch30 : List AxisRow := [replayAxis30, replayAxis31, replayAxis32, replayAxis33, replayAxis34, replayAxis35, replayAxis36, replayAxis37, replayAxis38, replayAxis39, replayAxis40, replayAxis41]
theorem replayAxisBatch30_checked : replayAxisBatch30.all AxisRow.checked = true := by
  simp only [replayAxisBatch30,List.all_cons,List.all_nil,replayAxis30_checked, replayAxis31_checked, replayAxis32_checked, replayAxis33_checked, replayAxis34_checked, replayAxis35_checked, replayAxis36_checked, replayAxis37_checked, replayAxis38_checked, replayAxis39_checked, replayAxis40_checked, replayAxis41_checked,Bool.and_self]

#print axioms replayAxisBatch30_checked
end ThreePrimeResidual.CubedContent
