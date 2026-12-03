import MagicSquareResearch.WitnessEdgeSieveLocal

namespace MagicSquares.Witness.EdgeSieve

def table5 : LocalTable where
  modulus := 5
  reps := #[1, 2, 5, 10]
  unitCount := 2
  roots := (.node 2 (.node 1 (.leaf [0]) (.leaf [1, 4])) (.node 3 (.leaf []) (.node 4 (.leaf []) (.leaf [2, 3]))))
  shapes := (.node 2 (.node 1 (.leaf [0, 1, 2, 3]) (.leaf [0])) (.node 3 (.leaf [1]) (.node 4 (.leaf [1]) (.leaf [0]))))
  decode := (.node 2 (.node 1 (.leaf (2, 1)) (.leaf (0, 1))) (.node 3 (.leaf (1, 1)) (.node 4 (.leaf (1, 2)) (.leaf (0, 2)))))
  bank := 170735679272041131340900720697990494461574562275699727698259658078733328322183939723287543953381919611156097796543239824326162828282503800646736400388875127968043580734713095948283918652155381877618308625753778111993179338699471034245957470038305470885059490258888076893384743700857391152592864006483294763244175049384520458198147858173978020060036458426008725037370001316969849402496915381104024629166394874801450573673299742431500256398176984797734849419204673826112060064982661857295

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem verify5 : Verified table5 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem necessary5 {d k : Tuple} {m y : ℤ} {n : ℕ}
    (hc : m.natAbs.Coprime n) (hf : ∀ i, factors m (n : ℤ) i = (d i : ℤ)*(k i : ℤ)^2)
    (hr : Residual m (n : ℤ) y) : keeps table5 d = true :=
  local_necessary table5 verify5 (p := 5) (e := 1)
    (by decide) (by decide) rfl hc hf hr

#print axioms necessary5

end MagicSquares.Witness.EdgeSieve
