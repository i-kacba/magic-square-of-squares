import MagicSquareResearch.Circle34225OtherClassSupport

/-! Local squareclass elimination on one secondary elliptic curve. -/
namespace Circle34225Other.Descent
open MagicSquareCircle289Twist (products)
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

def testsfalse (k j l : ℕ) := check 32 false k j l &&
  check 9 false k j l &&
  check 25 false k j l &&
  check 49 false k j l &&
  check 121 false k j l &&
  check 17 false k j l &&
  check 19 false k j l

def candidates : List (ℕ × ℕ × ℕ) := [(1,1,1),(11,165,15),(14,86210,301735),(19,8621,163799),(34,466,3961),(74,74,1),(74,1110,15),(154,948310,301735),(209,94831,163799),(259,1165,301735),(266,10,665),(1309,2035,22015),(1406,466,163799),(2849,7689,181041),(2849,12815,301735),(4921,185,665),(8806,10,22015),(15466,5126,163799)]

def ValidK (k : ℕ) := ∀ j∈products (psJ false), third k j∈products (psL false) →
    testsfalse k j (third k j)=true → (k,j,third k j)∈candidates
instance (k : ℕ) : Decidable (ValidK k) := by unfold ValidK; infer_instance

end Circle34225Other.Descent
