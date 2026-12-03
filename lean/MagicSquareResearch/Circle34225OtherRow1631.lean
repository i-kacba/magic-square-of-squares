import MagicSquareResearch.Circle34225OtherCandidates

/-! Common projective residue check for the signed magnitude 1631. -/
namespace Circle34225Other
open MagicSquareCircle289Twist (products)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row1631 : ∀ k∈products (leftPrimes 1631), ∀ l∈products (rightPrimes 1631),
    accepted 1631 k l=true → short 1631 k l=true := by decide +kernel

end Circle34225Other
