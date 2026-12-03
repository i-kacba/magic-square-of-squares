import MagicSquareResearch.ThreePrimeCubedContentAxisCertificate

/-! Kernel replay of the existing axis certificates 66 through 75. -/
namespace ThreePrimeResidual.CubedContent

def replayAxis66 : AxisRow := ⟨2000, 2, 21, [(.axis ⟨2, ![false,false,false], 1, 0, 2, 3, ![true,true,true], 4, 2, true, false, true⟩)] ++ List.replicate 2 (.axis ⟨3, ![false,false,false], 2, 1, 0, 2, ![true,true,false], 0, 2, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis66_checked : replayAxis66.checked = true := by decide +kernel

def replayAxis67 : AxisRow := ⟨2000, 22, 102, List.replicate 2 (.axis ⟨1, ![false,false,false], 2, 1, 0, 2, ![false,true,false], 0, 2, true, false, true⟩) ++ [(.axis ⟨2, ![true,false,false], 2, 0, 1, 3, ![false,false,true], 2, 4, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis67_checked : replayAxis67.checked = true := by decide +kernel

def replayAxis68 : AxisRow := ⟨2000, 22, 1002, List.replicate 2 (.axis ⟨1, ![false,false,false], 2, 1, 0, 2, ![false,true,false], 0, 2, true, false, true⟩) ++ [(.axis ⟨2, ![false,true,false], 1, 2, 0, 3, ![false,false,false], 0, 6, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis68_checked : replayAxis68.checked = true := by decide +kernel

def replayAxis69 : AxisRow := ⟨2000, 100, 202, List.replicate 4 (.axis ⟨2, ![false,false,false], 1, 2, 0, 4, ![false,true,false], 1, 1, false, false, false⟩) ++ [(.axis ⟨3, ![false,false,false], 2, 0, 1, 5, ![true,true,true], 4, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis69_checked : replayAxis69.checked = true := by decide +kernel

def replayAxis70 : AxisRow := ⟨2000, 102, 220, [(.axis ⟨0, ![false,true,false], 1, 2, 0, 5, ![true,false,false], 0, 6, true, false, true⟩)] ++ List.replicate 4 (.axis ⟨3, ![false,false,false], 1, 2, 0, 4, ![false,true,false], 1, 1, false, false, false⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis70_checked : replayAxis70.checked = true := by decide +kernel

def replayAxis71 : AxisRow := ⟨2000, 200, 212, List.replicate 2 (.content ⟨1, ![false,false,false], ![true,true,false], 4, 2, 0⟩) ++ [(.axis ⟨3, ![true,false,false], 1, 0, 2, 3, ![false,false,true], 2, 4, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis71_checked : replayAxis71.checked = true := by decide +kernel

def replayAxis72 : AxisRow := ⟨2000, 201, 220, [(.axis ⟨2, ![true,false,false], 1, 0, 2, 5, ![false,false,true], 2, 4, true, false, true⟩)] ++ List.replicate 2 (.axis ⟨3, ![false,false,false], 1, 2, 0, 4, ![false,true,false], 0, 2, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis72_checked : replayAxis72.checked = true := by decide +kernel

def replayAxis73 : AxisRow := ⟨2000, 201, 222, List.replicate 4 (.axis ⟨1, ![false,false,false], 2, 1, 0, 4, ![false,true,false], 1, 1, false, false, false⟩) ++ [(.axis ⟨2, ![true,false,false], 1, 0, 2, 5, ![false,false,true], 2, 4, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis73_checked : replayAxis73.checked = true := by decide +kernel

def replayAxis74 : AxisRow := ⟨2000, 202, 1002, [(.axis ⟨1, ![false,true,false], 1, 2, 0, 3, ![false,false,false], 0, 6, true, false, true⟩)] ++ List.replicate 2 (.axis ⟨2, ![false,false,false], 2, 1, 0, 2, ![false,true,false], 0, 2, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis74_checked : replayAxis74.checked = true := by decide +kernel

def replayAxis75 : AxisRow := ⟨2000, 202, 1022, List.replicate 2 (.axis ⟨2, ![false,false,false], 2, 1, 0, 2, ![false,true,false], 0, 2, true, false, true⟩) ++ [(.axis ⟨3, ![false,true,false], 1, 2, 0, 3, ![true,false,false], 0, 6, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis75_checked : replayAxis75.checked = true := by decide +kernel

def replayAxisBatch66 : List AxisRow := [replayAxis66, replayAxis67, replayAxis68, replayAxis69, replayAxis70, replayAxis71, replayAxis72, replayAxis73, replayAxis74, replayAxis75]
theorem replayAxisBatch66_checked : replayAxisBatch66.all AxisRow.checked = true := by
  simp only [replayAxisBatch66,List.all_cons,List.all_nil,replayAxis66_checked, replayAxis67_checked, replayAxis68_checked, replayAxis69_checked, replayAxis70_checked, replayAxis71_checked, replayAxis72_checked, replayAxis73_checked, replayAxis74_checked, replayAxis75_checked,Bool.and_self]

#print axioms replayAxisBatch66_checked
end ThreePrimeResidual.CubedContent
