import MagicSquareResearch.ThreePrimeCubedContentAxisCertificate

/-! Kernel replay of the existing axis certificates 18 through 29. -/
namespace ThreePrimeResidual.CubedContent

def replayAxis18 : AxisRow := ⟨1000, 12, 122, [(.content ⟨2, ![true,true,false], ![false,false,false], 0, 2, 1⟩)] ++ List.replicate 2 (.axis ⟨1, ![false,false,false], 2, 1, 0, 4, ![false,true,false], 1, 1, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis18_checked : replayAxis18.checked = true := by decide +kernel

def replayAxis19 : AxisRow := ⟨1000, 12, 1022, [(.content ⟨2, ![true,true,false], ![false,false,false], 0, 2, 1⟩)] ++ List.replicate 2 (.axis ⟨1, ![false,false,false], 2, 1, 0, 4, ![false,true,false], 1, 1, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis19_checked : replayAxis19.checked = true := by decide +kernel

def replayAxis20 : AxisRow := ⟨1000, 102, 201, [(.content ⟨1, ![false,false,false], ![true,false,true], 5, 0, 1⟩)] ++ [(.axis ⟨3, ![false,false,false], 0, 2, 1, 5, ![true,true,false], 5, 1, false, false, false⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis20_checked : replayAxis20.checked = true := by decide +kernel

def replayAxis21 : AxisRow := ⟨1000, 122, 201, List.replicate 3 (.content ⟨1, ![false,false,false], ![true,false,true], 5, 0, 1⟩) ++ [(.content ⟨3, ![false,true,false], ![false,false,true], 0, 0, 2⟩)] ++ List.replicate 2 (.axis ⟨0, ![false,false,false], 1, 2, 0, 0, ![true,false,true], 1, 1, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis21_checked : replayAxis21.checked = true := by decide +kernel

def replayAxis22 : AxisRow := ⟨1000, 201, 212, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 1⟩) ++ [(.axis ⟨2, ![true,false,false], 1, 0, 2, 5, ![false,false,true], 1, 5, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis22_checked : replayAxis22.checked = true := by decide +kernel

def replayAxis23 : AxisRow := ⟨1000, 201, 221, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 1⟩) ++ [(.axis ⟨2, ![true,false,false], 1, 0, 2, 5, ![false,false,true], 1, 5, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis23_checked : replayAxis23.checked = true := by decide +kernel

def replayAxis24 : AxisRow := ⟨1000, 201, 1020, List.replicate 2 (.content ⟨1, ![false,false,false], ![true,true,false], 5, 1, 0⟩) ++ [(.axis ⟨3, ![false,true,false], 1, 2, 0, 3, ![true,false,false], 0, 6, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis24_checked : replayAxis24.checked = true := by decide +kernel

def replayAxis25 : AxisRow := ⟨2000, 12, 21, List.replicate 2 (.content ⟨2, ![false,false,false], ![true,false,true], 4, 0, 1⟩) ++ [(.axis ⟨3, ![false,false,false], 1, 0, 2, 5, ![true,true,true], 4, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis25_checked : replayAxis25.checked = true := by decide +kernel

def replayAxis26 : AxisRow := ⟨2000, 12, 1022, [(.content ⟨2, ![true,true,false], ![false,false,false], 0, 2, 1⟩)] ++ List.replicate 2 (.axis ⟨1, ![false,false,false], 2, 1, 0, 4, ![false,true,false], 1, 1, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis26_checked : replayAxis26.checked = true := by decide +kernel

def replayAxis27 : AxisRow := ⟨2000, 102, 201, List.replicate 2 (.content ⟨1, ![false,false,false], ![true,false,true], 4, 0, 1⟩) ++ [(.axis ⟨3, ![false,false,false], 2, 0, 1, 5, ![true,true,true], 4, 2, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis27_checked : replayAxis27.checked = true := by decide +kernel

def replayAxis28 : AxisRow := ⟨2000, 201, 221, List.replicate 2 (.content ⟨0, ![false,false,false], ![true,false,false], 6, 0, 1⟩) ++ [(.axis ⟨2, ![true,false,false], 1, 0, 2, 5, ![false,false,true], 2, 4, true, false, true⟩)]⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis28_checked : replayAxis28.checked = true := by decide +kernel

def replayAxis29 : AxisRow := ⟨2000, 201, 1020, [(.content ⟨3, ![false,true,false], ![false,true,false], 0, 2, 1⟩)] ++ List.replicate 2 (.axis ⟨2, ![false,false,false], 1, 2, 0, 4, ![true,true,false], 1, 1, true, false, true⟩)⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem replayAxis29_checked : replayAxis29.checked = true := by decide +kernel

def replayAxisBatch18 : List AxisRow := [replayAxis18, replayAxis19, replayAxis20, replayAxis21, replayAxis22, replayAxis23, replayAxis24, replayAxis25, replayAxis26, replayAxis27, replayAxis28, replayAxis29]
theorem replayAxisBatch18_checked : replayAxisBatch18.all AxisRow.checked = true := by
  simp only [replayAxisBatch18,List.all_cons,List.all_nil,replayAxis18_checked, replayAxis19_checked, replayAxis20_checked, replayAxis21_checked, replayAxis22_checked, replayAxis23_checked, replayAxis24_checked, replayAxis25_checked, replayAxis26_checked, replayAxis27_checked, replayAxis28_checked, replayAxis29_checked,Bool.and_self]

#print axioms replayAxisBatch18_checked
end ThreePrimeResidual.CubedContent
