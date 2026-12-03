import MagicSquareResearch.MixedMordellWeilTranslation
import MagicSquareResearch.MixedKummerDuplicationCertificate

/-! Finite generation for the affine ideal class group of the mixed curve. -/
namespace MagicSquareCenter.MixedMordellWeil

open MixedCantorGeometry

theorem moduleFinite_affinePicard : Module.Finite ℤ AffinePicard :=
  affine_moduleFinite_of_duplication MixedKummerDuplication.duplicationCertificate

#print axioms moduleFinite_affinePicard

end MagicSquareCenter.MixedMordellWeil

