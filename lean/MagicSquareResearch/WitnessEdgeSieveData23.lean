import MagicSquareResearch.WitnessEdgeSieveLocal

namespace MagicSquares.Witness.EdgeSieve

def table23 : LocalTable where
  modulus := 23
  reps := #[1, 5, 23, 115]
  unitCount := 2
  roots := (.node 11 (.node 5 (.node 2 (.node 1 (.leaf [0]) (.leaf [1, 22])) (.node 3 (.leaf [5, 18]) (.node 4 (.leaf [7, 16]) (.leaf [2, 21])))) (.node 8 (.node 6 (.leaf []) (.node 7 (.leaf [11, 12]) (.leaf []))) (.node 9 (.leaf [10, 13]) (.node 10 (.leaf [3, 20]) (.leaf []))))) (.node 17 (.node 14 (.node 12 (.leaf []) (.node 13 (.leaf [9, 14]) (.leaf [6, 17]))) (.node 15 (.leaf []) (.node 16 (.leaf []) (.leaf [4, 19])))) (.node 20 (.node 18 (.leaf []) (.node 19 (.leaf [8, 15]) (.leaf []))) (.leaf []))))
  shapes := (.node 11 (.node 5 (.node 2 (.node 1 (.leaf [0, 1, 2, 3]) (.leaf [0])) (.leaf [0])) (.node 8 (.node 6 (.leaf [1]) (.node 7 (.leaf [0]) (.leaf [1]))) (.node 9 (.leaf [0]) (.node 10 (.leaf [0]) (.leaf [1]))))) (.node 17 (.node 14 (.node 12 (.leaf [1]) (.leaf [0])) (.node 15 (.leaf [1]) (.node 16 (.leaf [1]) (.leaf [0])))) (.node 20 (.node 18 (.leaf [1]) (.node 19 (.leaf [0]) (.leaf [1]))) (.leaf [1]))))
  decode := (.node 11 (.node 5 (.node 2 (.node 1 (.leaf (2, 1)) (.leaf (0, 1))) (.node 3 (.leaf (0, 5)) (.node 4 (.leaf (0, 7)) (.leaf (0, 2))))) (.node 8 (.node 6 (.leaf (1, 1)) (.node 7 (.leaf (0, 11)) (.leaf (1, 11)))) (.node 9 (.leaf (0, 10)) (.node 10 (.leaf (0, 3)) (.leaf (1, 5)))))) (.node 17 (.node 14 (.node 12 (.leaf (1, 4)) (.node 13 (.leaf (0, 9)) (.leaf (0, 6)))) (.node 15 (.leaf (1, 9)) (.node 16 (.leaf (1, 7)) (.leaf (0, 4))))) (.node 20 (.node 18 (.leaf (1, 10)) (.node 19 (.leaf (0, 8)) (.leaf (1, 6)))) (.node 21 (.leaf (1, 2)) (.node 22 (.leaf (1, 8)) (.leaf (1, 3)))))))
  bank := 44462416477094045854096776649086049668838936798634665130409966041946426165922772240396567071177208160057485864102226811430875392269942430701942509844631475820162953065674300650972201055052836562038272788898840061703495449923189521379842352044991838874828924729667730039546171890555419727234663130977691142754540784873113737658458786375829644532662619861223557160250270734561108970835617355784532778127041274121810528415018679396283448391689044696387700002131263385852400037391368962

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
theorem verify23 : Verified table23 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem necessary23 {d k : Tuple} {m y : ℤ} {n : ℕ}
    (hc : m.natAbs.Coprime n) (hf : ∀ i, factors m (n : ℤ) i = (d i : ℤ)*(k i : ℤ)^2)
    (hr : Residual m (n : ℤ) y) : keeps table23 d = true :=
  local_necessary table23 verify23 (p := 23) (e := 1)
    (by decide) (by decide) rfl hc hf hr

#print axioms necessary23

end MagicSquares.Witness.EdgeSieve
