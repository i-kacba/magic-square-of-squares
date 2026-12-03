import MagicSquareResearch.Circle34225OtherCandidates

/-! Common projective residue check for the signed magnitude 27727. -/
namespace Circle34225Other
open MagicSquareCircle289Twist (products)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

theorem row27727 : ∀ k∈products (leftPrimes 27727), ∀ l∈products (rightPrimes 27727),
    accepted 27727 k l=true → short 27727 k l=true := by decide +kernel

end Circle34225Other
