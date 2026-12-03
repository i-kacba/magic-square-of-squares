import MagicSquareResearch.Circle34225OtherCandidates

/-! Common projective residue check for the signed magnitude 1. -/
namespace Circle34225Other
open MagicSquareCircle289Twist (products)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1 : ∀ k∈products (leftPrimes 1), ∀ l∈products (rightPrimes 1),
    accepted 1 k l=true → short 1 k l=true := by decide +kernel

end Circle34225Other
