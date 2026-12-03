import MagicSquareResearch.Circle34225OtherCandidates

/-! Common projective residue check for the signed magnitude 3961. -/
namespace Circle34225Other
open MagicSquareCircle289Twist (products)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row3961 : ∀ k∈products (leftPrimes 3961), ∀ l∈products (rightPrimes 3961),
    accepted 3961 k l=true → short 3961 k l=true := by decide +kernel

end Circle34225Other
