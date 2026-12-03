import MagicSquareResearch.ThreePrimeCubedContentCoupledCertificate

/-! Further one-star exclusions from the same signed layout bounds. -/
namespace ThreePrimeResidual.CubedContent.SingleStar

def auditBatch10 : List Coupled.Row := [
  ⟨(10, 20, 201), [.axis (.content ⟨0, ![true,false,true], ![false,false,true], 1, 2, 1⟩)] ++ [.axis (.content ⟨2, ![true,true,true], ![false,false,false], 6, 2, 0⟩)] ++ [.pair ⟨true, 3, 0, 2, 1, 2⟩]⟩,
  ⟨(20, 20, 201), [.axis (.content ⟨0, ![true,false,true], ![false,false,true], 2, 2, 1⟩)] ++ [.axis (.content ⟨2, ![true,true,true], ![false,false,false], 6, 2, 0⟩)] ++ [.pair ⟨true, 3, 0, 2, 2, 2⟩]⟩,
  ⟨(1000, 12, 222), [.axis (.content ⟨0, ![true,true,true], ![false,false,true], 6, 0, 2⟩)] ++ [.axis (.content ⟨3, ![true,true,true], ![false,false,false], 5, 1, 0⟩)] ++ [.pair ⟨false, 2, 0, 3, 5, 0⟩]⟩,
  ⟨(2000, 12, 222), List.replicate 2 (.axis (.axis ⟨3, ![true,true,true], 1, 2, 0, 4, ![true,false,false], 1, 1, true, false, true⟩)) ++ [.pair ⟨false, 2, 0, 3, 4, 0⟩]⟩,
]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem auditBatch10_checked : auditBatch10.all Coupled.Row.checked = true := by decide +kernel

#print axioms auditBatch10_checked
end ThreePrimeResidual.CubedContent.SingleStar
