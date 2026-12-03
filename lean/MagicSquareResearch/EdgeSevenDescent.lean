import MagicSquareResearch.ThreePrimeBinaryQuartic

/-! The edge curve is the translated binary quartic descent model. -/
namespace MagicSquareEdgeSeven

theorem zero_ordinate {X Y : ℚ} (h : Y^2=X*(X-1)*(X+7)) : Y=0 := by
  apply ThreePrimeResidual.Physical.Binary.Quartic.zero_ordinate (x := X+7)
  change Y^2=(X+7)*((X+7)-7)*((X+7)-8)
  linear_combination h

#print axioms zero_ordinate
end MagicSquareEdgeSeven
