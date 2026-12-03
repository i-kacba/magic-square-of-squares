import MagicSquareResearch.ThreePrimeCubedContentCoupledCertificate

/-! Short kernel replay batch of the two-star profile exclusions. -/
namespace ThreePrimeResidual.CubedContent.Coupled

def batch18 : List Row := [
  ⟨(1000, 12, 120), List.replicate 22 (.axis (.content ⟨0, ![true,true,true], ![false,false,false], 6, 0, 0⟩)) ++ List.replicate 5 (.axis (.corner 2 true)) ++ List.replicate 16 (.pair ⟨false, 2, 0, 1, 1, 1⟩)⟩,
  ⟨(1000, 12, 201), [.axis (.content ⟨0, ![true,true,true], ![false,false,false], 6, 0, 0⟩)] ++ List.replicate 2 (.axis (.content ⟨1, ![true,true,true], ![false,false,false], 5, 0, 1⟩)) ++ List.replicate 4 (.pair ⟨false, 2, 0, 1, 1, 2⟩) ++ List.replicate 5 (.pair ⟨true, 3, 0, 2, 1, 1⟩)⟩,
  ⟨(1000, 12, 210), List.replicate 3 (.axis (.content ⟨1, ![true,true,true], ![false,false,false], 5, 0, 1⟩)) ++ List.replicate 2 (.pair ⟨false, 2, 0, 1, 1, 2⟩) ++ [.pair ⟨true, 2, 0, 1, 5, 2⟩]⟩,
  ⟨(1000, 12, 212), List.replicate 22 (.axis (.content ⟨0, ![true,true,true], ![false,false,true], 6, 0, 1⟩)) ++ [.axis (.corner 0 false)] ++ List.replicate 12 (.pair ⟨false, 2, 0, 1, 1, 2⟩) ++ List.replicate 14 (.pair ⟨true, 2, 0, 3, 5, 0⟩)⟩,
  ⟨(1000, 12, 221), [.axis (.content ⟨0, ![true,true,true], ![false,false,true], 6, 0, 1⟩)] ++ List.replicate 2 (.axis (.axis ⟨0, ![true,true,true], 0, 1, 2, 1, ![false,true,false], 1, 1, true, true, false⟩)) ++ [.pair ⟨false, 2, 0, 1, 1, 2⟩]⟩,
  ⟨(1000, 12, 1020), List.replicate 22 (.axis (.content ⟨0, ![true,true,true], ![false,false,false], 6, 0, 0⟩)) ++ List.replicate 5 (.axis (.corner 2 false)) ++ List.replicate 16 (.pair ⟨false, 2, 0, 1, 1, 1⟩)⟩,
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem batch18_checked : batch18.all Row.checked = true := by decide +kernel

#print axioms batch18_checked
end ThreePrimeResidual.CubedContent.Coupled
