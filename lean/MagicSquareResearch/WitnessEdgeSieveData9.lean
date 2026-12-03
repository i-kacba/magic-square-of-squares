import MagicSquareResearch.WitnessEdgeSieveLocal

namespace MagicSquares.Witness.EdgeSieve

def table9 : LocalTable where
  modulus := 9
  reps := #[1, 2, 3, 6]
  unitCount := 2
  roots := (.node 4 (.node 2 (.node 1 (.leaf [0, 3, 6]) (.leaf [1, 8])) (.leaf [])) (.node 6 (.node 5 (.leaf [2, 7]) (.leaf [])) (.node 7 (.leaf []) (.node 8 (.leaf [4, 5]) (.leaf [])))))
  shapes := (.node 4 (.node 2 (.node 1 (.leaf [0, 1, 2, 3]) (.leaf [0])) (.node 3 (.leaf [1]) (.leaf [2]))) (.node 6 (.node 5 (.leaf [0]) (.leaf [1])) (.node 7 (.leaf [3]) (.node 8 (.leaf [0]) (.leaf [1])))))
  decode := (.node 4 (.node 2 (.node 1 (.leaf (0, 0)) (.leaf (0, 1))) (.node 3 (.leaf (1, 1)) (.leaf (2, 1)))) (.node 6 (.node 5 (.leaf (0, 2)) (.leaf (1, 4))) (.node 7 (.leaf (3, 1)) (.node 8 (.leaf (0, 4)) (.leaf (1, 2))))))
  bank := 11382378618136075422729125025626287330026884268319343493996889298496834243763622323258234854283719777277742271460323334338074303985114474714570289109570470156194541661968763838050152436969305341172255209540405362327686499350666114043218176506144278463614390537089803158765482780857793054530298975635291796768204932475891945561258904395358749459495524288755339039459292289067730768610587397158267871584946707390635219599739766632768142995730811906416255071758799747694045744809408135170

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem verify9 : Verified table9 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem necessary9 {d k : Tuple} {m y : ℤ} {n : ℕ}
    (hc : m.natAbs.Coprime n) (hf : ∀ i, factors m (n : ℤ) i = (d i : ℤ)*(k i : ℤ)^2)
    (hr : Residual m (n : ℤ) y) : keeps table9 d = true :=
  local_necessary table9 verify9 (p := 3) (e := 2)
    (by decide) (by decide) rfl hc hf hr

#print axioms necessary9

end MagicSquares.Witness.EdgeSieve
