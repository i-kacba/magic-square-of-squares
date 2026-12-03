import MagicSquareResearch.ThreePrimeCubedContentAxisCertificate

/-! Kernel replay of the existing axis certificates 6 through 17. -/
namespace ThreePrimeResidual.CubedContent

def replayAxis6 : AxisRow := ⟨10, 120, 212, List.replicate 2 (.axis ⟨0, ![false,false,false], 0, 2, 1, 1, ![true,false,false], 1, 1, false, true, false⟩) ++ [(.axis ⟨2, ![false,false,false], 2, 0, 1, 0, ![true,true,false], 0, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis6_checked : replayAxis6.checked = true := by decide +kernel

def replayAxis7 : AxisRow := ⟨10, 120, 221, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 5, 0, 1⟩) ++ [(.axis ⟨3, ![true,false,false], 0, 2, 1, 5, ![false,false,false], 1, 5, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis7_checked : replayAxis7.checked = true := by decide +kernel

def replayAxis8 : AxisRow := ⟨10, 201, 212, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 5, 0, 1⟩) ++ [(.axis ⟨2, ![true,false,false], 0, 1, 2, 5, ![false,false,false], 0, 6, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis8_checked : replayAxis8.checked = true := by decide +kernel

def replayAxis9 : AxisRow := ⟨10, 201, 221, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 5, 0, 1⟩) ++ [(.axis ⟨2, ![true,false,false], 0, 1, 2, 5, ![false,false,false], 0, 6, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis9_checked : replayAxis9.checked = true := by decide +kernel

def replayAxis10 : AxisRow := ⟨10, 210, 212, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 5, 0, 1⟩) ++ [(.axis ⟨3, ![true,false,false], 0, 1, 2, 5, ![false,false,false], 0, 6, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis10_checked : replayAxis10.checked = true := by decide +kernel

def replayAxis11 : AxisRow := ⟨20, 12, 120, [(.axis ⟨2, ![false,false,false], 2, 0, 1, 1, ![true,true,false], 0, 2, true, false, true⟩)] ++ List.replicate 4 (.axis ⟨3, ![false,false,false], 1, 0, 2, 0, ![true,true,false], 1, 1, false, false, false⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis11_checked : replayAxis11.checked = true := by decide +kernel

def replayAxis12 : AxisRow := ⟨20, 12, 122, [(.axis ⟨2, ![true,false,false], 0, 2, 1, 3, ![false,false,false], 0, 6, true, false, true⟩)] ++ List.replicate 4 (.axis ⟨3, ![false,false,false], 1, 0, 2, 2, ![true,true,false], 1, 1, false, false, false⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis12_checked : replayAxis12.checked = true := by decide +kernel

def replayAxis13 : AxisRow := ⟨20, 21, 210, List.replicate 2 (.axis ⟨1, ![false,false,false], 0, 2, 1, 1, ![true,true,true], 1, 1, true, true, false⟩) ++ [(.axis ⟨2, ![false,false,false], 1, 0, 2, 0, ![true,true,false], 0, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis13_checked : replayAxis13.checked = true := by decide +kernel

def replayAxis14 : AxisRow := ⟨20, 102, 201, List.replicate 2 (.content ⟨1, ![false,false,false], ![true,false,true], 4, 0, 1⟩) ++ [(.axis ⟨3, ![false,false,false], 0, 2, 1, 5, ![true,true,true], 4, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis14_checked : replayAxis14.checked = true := by decide +kernel

def replayAxis15 : AxisRow := ⟨20, 120, 212, List.replicate 2 (.axis ⟨0, ![false,false,false], 0, 2, 1, 1, ![true,false,false], 1, 1, false, true, false⟩) ++ [(.axis ⟨2, ![false,false,false], 2, 0, 1, 0, ![true,true,false], 0, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis15_checked : replayAxis15.checked = true := by decide +kernel

def replayAxis16 : AxisRow := ⟨20, 122, 1022, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 4, 1, 0⟩) ++ [(.axis ⟨1, ![false,false,false], 2, 1, 0, 3, ![false,false,true], 4, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis16_checked : replayAxis16.checked = true := by decide +kernel

def replayAxis17 : AxisRow := ⟨1000, 12, 21, [(.content ⟨2, ![false,false,false], ![true,false,true], 5, 0, 1⟩)] ++ [(.axis ⟨3, ![false,false,false], 0, 1, 2, 5, ![true,true,false], 5, 1, false, false, false⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis17_checked : replayAxis17.checked = true := by decide +kernel

def replayAxisBatch6 : List AxisRow := [replayAxis6, replayAxis7, replayAxis8, replayAxis9, replayAxis10, replayAxis11, replayAxis12, replayAxis13, replayAxis14, replayAxis15, replayAxis16, replayAxis17]
theorem replayAxisBatch6_checked : replayAxisBatch6.all AxisRow.checked = true := by
  simp only [replayAxisBatch6,List.all_cons,List.all_nil,replayAxis6_checked, replayAxis7_checked, replayAxis8_checked, replayAxis9_checked, replayAxis10_checked, replayAxis11_checked, replayAxis12_checked, replayAxis13_checked, replayAxis14_checked, replayAxis15_checked, replayAxis16_checked, replayAxis17_checked,Bool.and_self]

#print axioms replayAxisBatch6_checked
end ThreePrimeResidual.CubedContent
