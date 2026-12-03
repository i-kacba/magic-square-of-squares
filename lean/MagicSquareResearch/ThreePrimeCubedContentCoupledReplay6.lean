import MagicSquareResearch.ThreePrimeCubedContentCoupledCertificate

/-! Short kernel replay batch of the two-star profile exclusions. -/
namespace ThreePrimeResidual.CubedContent.Coupled

def batch6 : List Row := [
  ⟨(20, 102, 122), [.axis (.content ⟨2, ![true,true,true], ![false,false,false], 6, 0, 0⟩)] ++ [.pair ⟨false, 1, 0, 2, 2, 2⟩] ++ [.pair ⟨true, 1, 2, 3, 2, 2⟩]⟩,
  ⟨(10, 12, 201), [.axis (.content ⟨2, ![true,true,true], ![false,false,false], 6, 0, 0⟩)] ++ List.replicate 2 (.pair ⟨false, 2, 0, 1, 0, 2⟩) ++ List.replicate 3 (.pair ⟨true, 3, 0, 2, 1, 1⟩)⟩,
  ⟨(10, 21, 201), List.replicate 3 (.axis (.content ⟨1, ![true,true,true], ![false,false,false], 5, 0, 1⟩)) ++ List.replicate 2 (.pair ⟨false, 3, 0, 1, 0, 2⟩) ++ [.pair ⟨true, 3, 0, 1, 6, 2⟩]⟩,
  ⟨(10, 102, 210), List.replicate 10 (.axis (.content ⟨1, ![true,true,true], ![false,false,false], 5, 0, 1⟩)) ++ List.replicate 3 (.axis (.corner 1 true)) ++ List.replicate 4 (.pair ⟨false, 1, 0, 2, 1, 1⟩) ++ List.replicate 8 (.pair ⟨true, 2, 0, 3, 0, 2⟩)⟩,
  ⟨(10, 122, 210), List.replicate 5 (.axis (.content ⟨0, ![true,true,true], ![false,true,false], 5, 1, 0⟩)) ++ [.axis (.corner 1 true)] ++ List.replicate 8 (.pair ⟨false, 1, 2, 3, 1, 1⟩) ++ List.replicate 11 (.pair ⟨true, 2, 0, 3, 0, 2⟩)⟩,
  ⟨(20, 21, 201), List.replicate 3 (.axis (.content ⟨2, ![true,true,true], ![false,false,false], 6, 1, 0⟩)) ++ [.pair ⟨false, 3, 0, 1, 0, 2⟩] ++ List.replicate 2 (.pair ⟨true, 3, 0, 1, 6, 2⟩)⟩,
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem batch6_checked : batch6.all Row.checked = true := by decide +kernel

#print axioms batch6_checked
end ThreePrimeResidual.CubedContent.Coupled
