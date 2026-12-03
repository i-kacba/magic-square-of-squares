import MagicSquareResearch.ThreePrimeCubedContentAxisCertificate

/-! Kernel replay of the existing axis certificates 54 through 65. -/
namespace ThreePrimeResidual.CubedContent

def replayAxis54 : AxisRow := ⟨1000, 2, 201, List.replicate 2 (.axis ⟨1, ![false,false,false], 0, 1, 2, 3, ![true,true,false], 5, 1, false, true, false⟩) ++ [(.axis ⟨3, ![false,false,false], 1, 2, 0, 2, ![true,true,false], 0, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis54_checked : replayAxis54.checked = true := by decide +kernel

def replayAxis55 : AxisRow := ⟨1000, 22, 102, List.replicate 2 (.axis ⟨1, ![false,false,false], 2, 1, 0, 2, ![false,true,false], 0, 2, true, false, true⟩) ++ [(.axis ⟨2, ![true,false,false], 2, 0, 1, 3, ![false,false,true], 1, 5, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis55_checked : replayAxis55.checked = true := by decide +kernel

def replayAxis56 : AxisRow := ⟨1000, 22, 1002, List.replicate 2 (.axis ⟨1, ![false,false,false], 2, 1, 0, 2, ![false,true,false], 0, 2, true, false, true⟩) ++ [(.axis ⟨2, ![false,true,false], 1, 2, 0, 3, ![false,false,false], 0, 6, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis56_checked : replayAxis56.checked = true := by decide +kernel

def replayAxis57 : AxisRow := ⟨1000, 100, 202, List.replicate 2 (.axis ⟨2, ![false,false,false], 1, 2, 0, 4, ![false,true,false], 1, 1, false, false, false⟩) ++ [(.axis ⟨3, ![false,false,false], 0, 2, 1, 5, ![true,true,false], 5, 1, false, false, false⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis57_checked : replayAxis57.checked = true := by decide +kernel

def replayAxis58 : AxisRow := ⟨1000, 102, 220, [(.axis ⟨0, ![false,true,false], 1, 2, 0, 5, ![true,false,false], 0, 6, true, false, true⟩)] ++ List.replicate 4 (.axis ⟨3, ![false,false,false], 1, 2, 0, 4, ![false,true,false], 1, 1, false, false, false⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis58_checked : replayAxis58.checked = true := by decide +kernel

def replayAxis59 : AxisRow := ⟨1000, 200, 212, List.replicate 4 (.axis ⟨1, ![false,false,false], 2, 1, 0, 2, ![true,true,false], 1, 1, true, false, false⟩) ++ [(.axis ⟨3, ![true,false,false], 1, 0, 2, 3, ![false,false,true], 1, 5, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis59_checked : replayAxis59.checked = true := by decide +kernel

def replayAxis60 : AxisRow := ⟨1000, 201, 220, [(.axis ⟨2, ![true,false,false], 1, 0, 2, 5, ![false,false,true], 1, 5, true, false, true⟩)] ++ List.replicate 2 (.axis ⟨3, ![false,false,false], 1, 2, 0, 4, ![false,true,false], 0, 2, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis60_checked : replayAxis60.checked = true := by decide +kernel

def replayAxis61 : AxisRow := ⟨1000, 201, 222, List.replicate 4 (.axis ⟨1, ![false,false,false], 2, 1, 0, 4, ![false,true,false], 1, 1, false, false, false⟩) ++ [(.axis ⟨2, ![true,false,false], 1, 0, 2, 5, ![false,false,true], 1, 5, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis61_checked : replayAxis61.checked = true := by decide +kernel

def replayAxis62 : AxisRow := ⟨1000, 202, 1002, [(.axis ⟨1, ![false,true,false], 1, 2, 0, 3, ![false,false,false], 0, 6, true, false, true⟩)] ++ List.replicate 2 (.axis ⟨2, ![false,false,false], 2, 1, 0, 2, ![false,true,false], 0, 2, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis62_checked : replayAxis62.checked = true := by decide +kernel

def replayAxis63 : AxisRow := ⟨1000, 202, 1022, List.replicate 2 (.axis ⟨2, ![false,false,false], 2, 1, 0, 2, ![false,true,false], 0, 2, true, false, true⟩) ++ [(.axis ⟨3, ![false,true,false], 1, 2, 0, 3, ![true,false,false], 0, 6, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis63_checked : replayAxis63.checked = true := by decide +kernel

def replayAxis64 : AxisRow := ⟨2000, 1, 22, List.replicate 4 (.axis ⟨1, ![false,false,false], 2, 1, 0, 4, ![false,true,false], 1, 1, false, false, false⟩) ++ [(.axis ⟨2, ![false,false,false], 1, 0, 2, 5, ![true,true,true], 4, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis64_checked : replayAxis64.checked = true := by decide +kernel

def replayAxis65 : AxisRow := ⟨2000, 1, 202, [(.content ⟨1, ![true,true,false], ![false,false,false], 0, 1, 2⟩)] ++ [(.content ⟨3, ![false,false,false], ![true,true,false], 4, 2, 0⟩)] ++ List.replicate 2 (.axis ⟨2, ![false,false,false], 1, 2, 0, 4, ![false,true,true], 1, 1, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis65_checked : replayAxis65.checked = true := by decide +kernel

def replayAxisBatch54 : List AxisRow := [replayAxis54, replayAxis55, replayAxis56, replayAxis57, replayAxis58, replayAxis59, replayAxis60, replayAxis61, replayAxis62, replayAxis63, replayAxis64, replayAxis65]
theorem replayAxisBatch54_checked : replayAxisBatch54.all AxisRow.checked = true := by
  simp only [replayAxisBatch54,List.all_cons,List.all_nil,replayAxis54_checked, replayAxis55_checked, replayAxis56_checked, replayAxis57_checked, replayAxis58_checked, replayAxis59_checked, replayAxis60_checked, replayAxis61_checked, replayAxis62_checked, replayAxis63_checked, replayAxis64_checked, replayAxis65_checked,Bool.and_self]

#print axioms replayAxisBatch54_checked
end ThreePrimeResidual.CubedContent
