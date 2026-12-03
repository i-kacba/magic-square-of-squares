import MagicSquareResearch.Rank5544PlacesProduct
import MagicSquareResearch.HilbertReciprocity

/-! Unconditional diagonal-cover exclusions from rational Hilbert reciprocity. -/
namespace MagicSquareRank5544
open MagicSquareCorner5544

/-- The middle-root 2-torsion triple changes B to the auxiliary partner modulo squares. -/
theorem translated_partner_squareclass (i : Fin 3) :
    IsSquare (classB i * (![roots 1,roots 1*(roots 1-roots 2),roots 1-roots 2] : Fin 3 → ℤ) i *
      Translated.partner i) := by
  fin_cases i <;> decide +kernel

/-- The diagonal cover A has no primitive rational point in the affine chart. -/
theorem no_global_classA : ¬GlobalPoint classA :=
  Translated.no_global_of_reciprocity (@hilbertFormula_mul_left)
    hilbertFormula_eq_one_or hilbert_reciprocity false

/-- The product class AB is independently obstructed by the same partner. -/
theorem no_global_classAB : ¬GlobalPoint classAB :=
  Translated.no_global_of_reciprocity (@hilbertFormula_mul_left)
    hilbertFormula_eq_one_or hilbert_reciprocity true

#print axioms translated_partner_squareclass
#print axioms no_global_classA
#print axioms no_global_classAB
end MagicSquareRank5544

