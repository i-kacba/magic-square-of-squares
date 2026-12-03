import MagicSquareResearch.ThreePrimeCubedContentCoupledCertificate

/-! Kernel replay of one-star bounds from the physical signed layout. -/
namespace ThreePrimeResidual.CubedContent.SingleStar

def auditBatch0 : List Coupled.Row := [
  ⟨(10, 2, 210), [.axis (.content ⟨0, ![false,false,true], ![false,true,false], 0, 2, 1⟩)] ++ List.replicate 6 (.axis (.content ⟨3, ![true,true,true], ![false,false,false], 5, 2, 0⟩)) ++ List.replicate 3 (.pair ⟨true, 2, 0, 1, 6, 2⟩)⟩,
  ⟨(1000, 2, 210), [.axis (.content ⟨0, ![true,true,true], ![false,false,false], 6, 0, 0⟩)] ++ List.replicate 3 (.axis (.content ⟨3, ![true,true,true], ![false,false,false], 5, 2, 0⟩)) ++ List.replicate 2 (.pair ⟨true, 2, 0, 1, 5, 2⟩)⟩,
  ⟨(1000, 2, 212), [.axis (.content ⟨0, ![true,true,true], ![false,false,true], 6, 0, 1⟩)] ++ [.axis (.content ⟨3, ![true,true,true], ![false,false,false], 5, 2, 0⟩)] ++ [.pair ⟨true, 2, 0, 3, 5, 0⟩]⟩,
  ⟨(1000, 12, 200), [.axis (.content ⟨0, ![true,true,true], ![false,false,false], 6, 0, 0⟩)] ++ List.replicate 3 (.axis (.content ⟨1, ![true,true,true], ![false,false,false], 5, 0, 2⟩)) ++ List.replicate 2 (.pair ⟨false, 2, 0, 1, 1, 2⟩)⟩,
  ⟨(1000, 12, 220), [.axis (.content ⟨0, ![false,false,true], ![false,true,false], 0, 1, 2⟩)] ++ List.replicate 4 (.axis (.axis ⟨3, ![true,true,true], 1, 2, 0, 4, ![true,false,false], 1, 1, true, false, false⟩)) ++ [.pair ⟨false, 2, 0, 1, 1, 2⟩]⟩,
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem auditBatch0_checked : auditBatch0.all Coupled.Row.checked = true := by decide +kernel

#print axioms auditBatch0_checked
end ThreePrimeResidual.CubedContent.SingleStar
