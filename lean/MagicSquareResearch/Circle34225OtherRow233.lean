import MagicSquareResearch.Circle34225OtherCandidates

/-! Common projective residue check for the signed magnitude 233. -/
namespace Circle34225Other
open MagicSquareCircle289Twist (products)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row233 : ∀ k∈products (leftPrimes 233), ∀ l∈products (rightPrimes 233),
    accepted 233 k l=true → short 233 k l=true := by decide +kernel

end Circle34225Other
