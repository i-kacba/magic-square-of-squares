import MagicSquareResearch.ThreePrimeCubedContentCoupledCertificate

/-! Short kernel replay batch of the two-star profile exclusions. -/
namespace ThreePrimeResidual.CubedContent.Coupled

def batch0 : List Row := [
  ⟨(10, 102, 221), List.replicate 2 (.axis (.content ⟨0, ![true,true,true], ![false,false,true], 5, 0, 1⟩)) ++ [.axis (.content ⟨2, ![true,true,true], ![false,false,false], 6, 0, 0⟩)] ++ List.replicate 4 (.pair ⟨false, 1, 0, 2, 1, 2⟩) ++ List.replicate 5 (.pair ⟨true, 3, 1, 2, 1, 1⟩)⟩,
  ⟨(10, 122, 201), List.replicate 2 (.axis (.content ⟨0, ![true,true,true], ![false,true,false], 5, 1, 0⟩)) ++ List.replicate 2 (.axis (.content ⟨1, ![true,true,true], ![false,false,false], 5, 0, 1⟩)) ++ List.replicate 6 (.pair ⟨false, 1, 2, 3, 1, 1⟩) ++ List.replicate 5 (.pair ⟨true, 3, 0, 2, 1, 2⟩)⟩,
  ⟨(1000, 102, 210), [.axis (.content ⟨0, ![true,true,true], ![false,false,false], 6, 0, 0⟩)] ++ [.axis (.content ⟨1, ![true,true,true], ![false,false,false], 5, 0, 1⟩)] ++ List.replicate 4 (.pair ⟨false, 1, 0, 2, 1, 1⟩) ++ List.replicate 3 (.pair ⟨true, 2, 0, 3, 1, 2⟩)⟩,
  ⟨(2000, 102, 210), List.replicate 3 (.axis (.content ⟨0, ![true,true,true], ![false,false,false], 6, 0, 0⟩)) ++ List.replicate 2 (.pair ⟨false, 1, 0, 2, 2, 1⟩) ++ List.replicate 2 (.pair ⟨true, 2, 0, 1, 4, 1⟩)⟩,
  ⟨(10, 12, 210), [.pair ⟨false, 2, 0, 1, 0, 2⟩] ++ [.pair ⟨true, 2, 0, 3, 0, 2⟩]⟩,
  ⟨(20, 12, 210), [.pair ⟨false, 2, 0, 1, 0, 2⟩] ++ [.pair ⟨true, 2, 0, 3, 0, 2⟩]⟩,
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem batch0_checked : batch0.all Row.checked = true := by decide +kernel

#print axioms batch0_checked
end ThreePrimeResidual.CubedContent.Coupled
