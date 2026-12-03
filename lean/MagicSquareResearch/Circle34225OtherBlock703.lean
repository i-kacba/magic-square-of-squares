import MagicSquareResearch.Circle34225OtherClassRanges

/-! Subset of the prime-support enumeration for the first elliptic curve. -/
namespace Circle34225Other.Descent
open MagicSquareCircle289Twist (products)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem block703 : ∀ k∈products [2,5,7,11,17], ValidK (703*k) := by decide +kernel

end Circle34225Other.Descent
