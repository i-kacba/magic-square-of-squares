import MagicSquareResearch.ThreePrimeCubedContentCoupledCertificate

/-! Short kernel replay batch of the two-star profile exclusions. -/
namespace ThreePrimeResidual.CubedContent.Coupled

def batch12 : List Row := [
  ⟨(20, 102, 210), List.replicate 2 (.axis (.content ⟨2, ![true,true,true], ![false,false,false], 6, 0, 0⟩)) ++ List.replicate 6 (.pair ⟨false, 1, 0, 2, 2, 1⟩) ++ List.replicate 5 (.pair ⟨true, 2, 0, 3, 0, 2⟩)⟩,
  ⟨(20, 102, 212), List.replicate 2 (.axis (.content ⟨2, ![true,true,true], ![false,false,false], 6, 0, 0⟩)) ++ [.axis (.corner 1 true)] ++ List.replicate 4 (.pair ⟨true, 2, 1, 3, 0, 1⟩)⟩,
  ⟨(20, 102, 1022), List.replicate 22 (.axis (.content ⟨2, ![true,true,true], ![false,false,false], 6, 0, 0⟩)) ++ List.replicate 5 (.axis (.corner 2 false)) ++ List.replicate 16 (.pair ⟨false, 1, 0, 2, 2, 1⟩)⟩,
  ⟨(20, 120, 201), List.replicate 15 (.axis (.content ⟨1, ![true,true,true], ![false,false,false], 4, 0, 1⟩)) ++ List.replicate 8 (.pair ⟨false, 1, 0, 3, 0, 1⟩) ++ List.replicate 2 (.pair ⟨true, 3, 0, 1, 6, 1⟩)⟩,
  ⟨(20, 122, 210), List.replicate 2 (.axis (.content ⟨2, ![true,true,true], ![false,false,false], 6, 0, 0⟩)) ++ List.replicate 6 (.pair ⟨false, 1, 2, 3, 2, 1⟩) ++ List.replicate 5 (.pair ⟨true, 2, 0, 3, 0, 2⟩)⟩,
  ⟨(20, 201, 212), [.axis (.content ⟨2, ![true,true,true], ![false,false,false], 6, 0, 0⟩)] ++ [.pair ⟨false, 3, 0, 1, 6, 0⟩] ++ [.pair ⟨true, 2, 1, 3, 0, 1⟩]⟩,
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem batch12_checked : batch12.all Row.checked = true := by decide +kernel

#print axioms batch12_checked
end ThreePrimeResidual.CubedContent.Coupled
