import MagicSquareResearch.ThreePrimeCubedContentAxisCertificate

/-! Kernel replay of the existing axis certificates 0 through 5. -/
namespace ThreePrimeResidual.CubedContent

def replayAxis0 : AxisRow := ⟨10, 12, 122, [(.axis ⟨2, ![true,false,false], 0, 2, 1, 3, ![false,false,false], 0, 6, true, false, true⟩)] ++ List.replicate 4 (.axis ⟨3, ![false,false,false], 1, 0, 2, 2, ![true,true,false], 1, 1, false, false, false⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis0_checked : replayAxis0.checked = true := by decide +kernel

def replayAxis1 : AxisRow := ⟨10, 21, 102, [(.content ⟨1, ![true,true,false], ![false,false,false], 0, 0, 2⟩)] ++ List.replicate 3 (.content ⟨3, ![false,false,false], ![true,false,true], 5, 0, 1⟩) ++ List.replicate 2 (.axis ⟨2, ![false,false,false], 0, 1, 2, 0, ![true,true,true], 1, 1, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis1_checked : replayAxis1.checked = true := by decide +kernel

def replayAxis2 : AxisRow := ⟨10, 21, 210, List.replicate 2 (.axis ⟨1, ![false,false,false], 0, 2, 1, 1, ![true,true,true], 1, 1, true, true, false⟩) ++ [(.axis ⟨2, ![false,false,false], 1, 0, 2, 0, ![true,true,false], 0, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis2_checked : replayAxis2.checked = true := by decide +kernel

def replayAxis3 : AxisRow := ⟨10, 102, 201, [(.content ⟨1, ![false,false,false], ![true,false,true], 5, 0, 1⟩)] ++ [(.axis ⟨3, ![false,false,false], 2, 0, 1, 5, ![true,true,false], 5, 1, false, false, false⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis3_checked : replayAxis3.checked = true := by decide +kernel

def replayAxis4 : AxisRow := ⟨10, 102, 212, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 5, 0, 1⟩) ++ [(.axis ⟨2, ![true,false,false], 0, 2, 1, 5, ![false,false,false], 0, 6, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis4_checked : replayAxis4.checked = true := by decide +kernel

def replayAxis5 : AxisRow := ⟨10, 120, 201, List.replicate 3 (.content ⟨1, ![false,false,false], ![true,false,true], 5, 0, 1⟩) ++ [(.content ⟨3, ![false,true,false], ![false,false,true], 0, 0, 2⟩)] ++ List.replicate 2 (.axis ⟨2, ![false,false,false], 0, 2, 1, 0, ![true,true,true], 1, 1, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis5_checked : replayAxis5.checked = true := by decide +kernel

def replayAxisBatch0 : List AxisRow := [replayAxis0, replayAxis1, replayAxis2, replayAxis3, replayAxis4, replayAxis5]
theorem replayAxisBatch0_checked : replayAxisBatch0.all AxisRow.checked = true := by
  simp only [replayAxisBatch0,List.all_cons,List.all_nil,replayAxis0_checked, replayAxis1_checked, replayAxis2_checked, replayAxis3_checked, replayAxis4_checked, replayAxis5_checked,Bool.and_self]

#print axioms replayAxisBatch0_checked
end ThreePrimeResidual.CubedContent
