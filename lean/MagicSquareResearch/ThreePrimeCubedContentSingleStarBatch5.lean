import MagicSquareResearch.ThreePrimeCubedContentCoupledCertificate

/-! Kernel replay of one-star bounds from the physical signed layout. -/
namespace ThreePrimeResidual.CubedContent.SingleStar

def auditBatch5 : List Coupled.Row := [
  ⟨(1000, 22, 201), [.axis (.content ⟨0, ![false,true,true], ![false,true,false], 0, 2, 1⟩)] ++ List.replicate 4 (.axis (.axis ⟨1, ![true,true,true], 1, 2, 0, 2, ![true,false,false], 1, 1, true, false, true⟩)) ++ [.pair ⟨true, 3, 0, 1, 5, 2⟩]⟩,
  ⟨(2000, 2, 210), List.replicate 2 (.axis (.content ⟨3, ![true,true,true], ![false,false,false], 4, 2, 0⟩)) ++ [.pair ⟨true, 2, 0, 1, 4, 2⟩]⟩,
  ⟨(2000, 12, 200), [.axis (.content ⟨1, ![true,true,true], ![false,false,false], 4, 0, 2⟩)] ++ [.pair ⟨false, 2, 0, 1, 2, 2⟩]⟩,
  ⟨(2000, 12, 220), [.axis (.content ⟨0, ![false,false,true], ![false,true,false], 0, 1, 2⟩)] ++ List.replicate 4 (.axis (.axis ⟨3, ![true,true,true], 1, 2, 0, 4, ![true,false,false], 1, 1, true, false, true⟩)) ++ [.pair ⟨false, 2, 0, 1, 2, 2⟩]⟩,
  ⟨(2000, 22, 201), [.axis (.content ⟨0, ![false,true,true], ![false,true,false], 0, 2, 1⟩)] ++ List.replicate 4 (.axis (.axis ⟨1, ![true,true,true], 1, 2, 0, 2, ![true,false,false], 1, 1, true, false, true⟩)) ++ [.pair ⟨true, 3, 0, 1, 4, 2⟩]⟩,
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem auditBatch5_checked : auditBatch5.all Coupled.Row.checked = true := by decide +kernel

#print axioms auditBatch5_checked
end ThreePrimeResidual.CubedContent.SingleStar
