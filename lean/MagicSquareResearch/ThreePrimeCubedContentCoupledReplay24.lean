import MagicSquareResearch.ThreePrimeCubedContentCoupledCertificate

/-! Short kernel replay batch of the two-star profile exclusions. -/
namespace ThreePrimeResidual.CubedContent.Coupled

def batch24 : List Row := [
  ⟨(1000, 201, 1002), [.axis (.content ⟨0, ![true,true,true], ![false,false,false], 6, 0, 0⟩)] ++ List.replicate 2 (.pair ⟨true, 0, 1, 2, 0, 2⟩) ++ List.replicate 3 (.pair ⟨false, 3, 0, 2, 1, 1⟩)⟩,
  ⟨(2000, 12, 120), List.replicate 22 (.axis (.content ⟨0, ![true,true,true], ![false,false,false], 6, 0, 0⟩)) ++ List.replicate 5 (.axis (.corner 2 true)) ++ List.replicate 16 (.pair ⟨false, 2, 0, 1, 2, 1⟩)⟩,
  ⟨(2000, 12, 201), List.replicate 5 (.axis (.corner 0 false)) ++ List.replicate 14 (.pair ⟨false, 2, 0, 1, 2, 2⟩) ++ List.replicate 6 (.pair ⟨true, 3, 0, 1, 4, 2⟩) ++ List.replicate 12 (.pair ⟨true, 3, 0, 2, 2, 1⟩)⟩,
  ⟨(2000, 12, 210), [.axis (.corner 0 false)] ++ List.replicate 2 (.pair ⟨false, 2, 0, 1, 2, 2⟩) ++ List.replicate 2 (.pair ⟨true, 2, 0, 1, 4, 2⟩)⟩,
  ⟨(2000, 12, 212), [.axis (.content ⟨0, ![true,true,true], ![false,false,true], 6, 0, 1⟩)] ++ [.axis (.content ⟨2, ![false,true,true], ![false,false,true], 2, 0, 2⟩)] ++ [.pair ⟨false, 2, 0, 1, 2, 2⟩]⟩,
  ⟨(2000, 12, 221), [.axis (.content ⟨3, ![true,true,true], ![false,false,false], 4, 1, 0⟩)] ++ [.pair ⟨false, 2, 0, 1, 2, 2⟩] ++ List.replicate 2 (.pair ⟨true, 3, 1, 2, 0, 1⟩)⟩,
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem batch24_checked : batch24.all Row.checked = true := by decide +kernel

#print axioms batch24_checked
end ThreePrimeResidual.CubedContent.Coupled
