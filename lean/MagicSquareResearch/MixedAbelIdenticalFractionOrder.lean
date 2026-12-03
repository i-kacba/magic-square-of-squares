import MagicSquareResearch.MixedAbelIdenticalFractionInfinity
import MagicSquareResearch.MixedAbelDiskDivisorOrder

/-! The two fraction field extensions of the punctured restriction agree. -/
namespace MagicSquareCenter.MixedAbelIdenticalFraction

open MixedAbelDiskDivisor

@[simp] theorem reciprocalFunction_eq_infinityFunction (S : InfinityChart) :
    reciprocalFunction S = infinityFunction S :=
  reciprocalFunction_unique S (infinityFunction S) (infinityFunction_apply S)

#print axioms reciprocalFunction_eq_infinityFunction

end MagicSquareCenter.MixedAbelIdenticalFraction

