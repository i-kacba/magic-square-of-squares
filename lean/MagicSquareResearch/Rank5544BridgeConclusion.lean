import MagicSquareResearch.Rank5544PlacesExclusions
import MagicSquareResearch.Rank5544ClassB

/-! The three diagonal-cover obstructions close the rank premise for the 5544/7225 corner. -/
namespace MagicSquareRank5544

theorem rankInput5544 : MagicSquareCommonAbscissa.RankInput :=
  rankInput_of_three no_global_classA no_global_classB no_global_classAB

theorem corner5544_no_box {v : ℚ} (hv : v≠0) : ¬MagicSquareCorner.Box (5544/7225) v :=
  MagicSquareCommonAbscissa.corner5544_excluded rankInput5544 hv

#print axioms rankInput5544
#print axioms corner5544_no_box
end MagicSquareRank5544

