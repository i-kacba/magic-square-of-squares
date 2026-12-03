import MagicSquareResearch.ThreePrimeCubedContentCoupledCertificate

/-! Short kernel replay batch of the two-star profile exclusions. -/
namespace ThreePrimeResidual.CubedContent.Coupled

def batch30 : List Row := [
  ⟨(2000, 12, 1020), List.replicate 22 (.axis (.content ⟨0, ![true,true,true], ![false,false,false], 6, 0, 0⟩)) ++ List.replicate 5 (.axis (.corner 2 false)) ++ List.replicate 16 (.pair ⟨false, 2, 0, 1, 2, 1⟩)⟩,
  ⟨(2000, 122, 201), [.axis (.corner 0 false)] ++ List.replicate 6 (.pair ⟨false, 1, 2, 3, 0, 1⟩) ++ List.replicate 5 (.pair ⟨true, 3, 0, 2, 2, 2⟩)⟩,
  ⟨(2000, 201, 1002), List.replicate 7 (.axis (.content ⟨0, ![true,true,true], ![false,false,false], 6, 0, 0⟩)) ++ List.replicate 5 (.pair ⟨true, 0, 1, 2, 0, 2⟩) ++ List.replicate 6 (.pair ⟨false, 3, 0, 1, 4, 1⟩)⟩,
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem batch30_checked : batch30.all Row.checked = true := by decide +kernel

#print axioms batch30_checked
end ThreePrimeResidual.CubedContent.Coupled
