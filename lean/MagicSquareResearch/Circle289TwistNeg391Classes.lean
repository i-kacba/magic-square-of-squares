import MagicSquareResearch.Circle289TwistNeg391P2
import MagicSquareResearch.Circle289TwistNeg391P3
import MagicSquareResearch.Circle289TwistNeg391P5
import MagicSquareResearch.Circle289TwistNeg391P17
import MagicSquareResearch.Circle289TwistNeg391P23

/-! Intersection of the local images for this twist. -/
namespace MagicSquareCircle289Twist.DNeg391

theorem rows {k j l : ℕ} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)
    (sq : IsSquare (k*j*l)) (r : IntegralRow (-391) k j l) : (k=1 ∧ j=1 ∧ l=1) ∨ (k=1 ∧ j=391 ∧ l=391) := by
  have tab : ∀ k ∈ K, ∀ j ∈ J, ∀ l ∈ L, IsSquare (k*j*l) →
      possible m2 (-391) k j l = true →
      possible m3 (-391) k j l = true →
      possible m5 (-391) k j l = true →
      possible m17 (-391) k j l = true →
      possible m23 (-391) k j l = true →
      (k=1 ∧ j=1 ∧ l=1) ∨ (k=1 ∧ j=391 ∧ l=391) := by decide +kernel
  exact tab k hk j hj l hl sq (sieve2 hk hj hl r) (sieve3 hk hj hl r) (sieve5 hk hj hl r) (sieve17 hk hj hl r) (sieve23 hk hj hl r)

end MagicSquareCircle289Twist.DNeg391
