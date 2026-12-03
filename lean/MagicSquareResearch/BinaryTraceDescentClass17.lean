import MagicSquareResearch.BinaryTraceDescentConclusion
import MagicSquareResearch.BinaryLastCompositeCurve

/-! The two cubic class lists suffice for the existing physical trace argument. -/
namespace ThreePrimeResidual.Physical.Binary.Last.Composite
open MagicSquareCenter

theorem excluded_of_ideal_classes (one : BinaryTraceDescent.OneClassList)
    (five : BinaryTraceDescent.MinusFiveClassList)
    {A : Fin 3 → G} (B : Blocks A) {m x y : ℤ}
    (distinct : (grid m x y).Injective2) (fit : Fits (namedWord 17 A) x y) : False :=
  excluded_of_rational_points
    (fun _ _ h => BinaryTraceDescent.rational_one_of_classes one h)
    (fun _ _ h => BinaryTraceDescent.rational_minus_five_of_classes five h)
    B distinct fit

#print axioms excluded_of_ideal_classes
end ThreePrimeResidual.Physical.Binary.Last.Composite

