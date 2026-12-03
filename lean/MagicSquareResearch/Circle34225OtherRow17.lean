import MagicSquareResearch.Circle34225OtherCandidates

/-! Common projective residue check for the signed magnitude 17. -/
namespace Circle34225Other
open MagicSquareCircle289Twist (products)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row17 : ∀ k∈products (leftPrimes 17), ∀ l∈products (rightPrimes 17),
    accepted 17 k l=true → short 17 k l=true := by decide +kernel

end Circle34225Other
