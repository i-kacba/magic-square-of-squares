import MagicSquareResearch.ThreePrimeCubedContentScope

/-! Compact enumeration of the physical orbit image. -/
namespace ThreePrimeResidual.CubedContent.Geometry

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem geometric_count : geometricCodes.length = 396 := by decide +kernel

#print axioms geometric_count
end ThreePrimeResidual.CubedContent.Geometry
