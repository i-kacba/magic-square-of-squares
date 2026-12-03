import MagicSquareResearch.Circle34225OtherCandidates

/-! Common projective residue check for the signed magnitude 119. -/
namespace Circle34225Other
open MagicSquareCircle289Twist (products)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row119 : ∀ k∈products (leftPrimes 119), ∀ l∈products (rightPrimes 119),
    accepted 119 k l=true → short 119 k l=true := by decide +kernel

end Circle34225Other
