import MagicSquareResearch.EdgeJ01GammaData

/-! Each partition is checked against its supplied coefficients. The
scale in the final trace is certified by summing the ten checked rows. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan.GammaFormula

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem partition_certificate (j : Fin 10) :
    partitionRow suppliedCovariants suppliedFactors j = (true, suppliedSummands j) := by
  fin_cases j <;> decide +kernel

theorem sum_of_certified_summands :
    (List.ofFn suppliedSummands).foldl add [] = scaledGammaCoefficients := by
  decide +kernel

theorem certified_trace :
    (∀ j, (partitionRow suppliedCovariants suppliedFactors j).1 = true) ∧
    traceCoefficients suppliedCovariants suppliedFactors = scaledGammaCoefficients := by
  have check (j : Fin 10) := partition_certificate j
  refine ⟨fun j => congrArg Prod.fst (check j), ?_⟩
  have hs : (fun j => (partitionRow suppliedCovariants suppliedFactors j).2) =
      suppliedSummands := funext fun j => congrArg Prod.snd (check j)
  calc
    traceCoefficients suppliedCovariants suppliedFactors =
        (List.ofFn suppliedSummands).foldl add [] :=
      congrArg (fun f => (List.ofFn f).foldl add []) hs
    _ = _ := sum_of_certified_summands

#print axioms partition_certificate
#print axioms sum_of_certified_summands
#print axioms certified_trace

end MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan.GammaFormula
