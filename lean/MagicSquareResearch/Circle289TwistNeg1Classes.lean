import MagicSquareResearch.Circle289TwistNeg1P2
import MagicSquareResearch.Circle289TwistNeg1P3
import MagicSquareResearch.Circle289TwistNeg1P5
import MagicSquareResearch.Circle289TwistNeg1P17

/-! Intersection of the local images for this twist. -/
namespace MagicSquareCircle289Twist.DNeg1

theorem rows {k j l : ℕ} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)
    (sq : IsSquare (k*j*l)) (r : IntegralRow (-1) k j l) : (k=1 ∧ j=1 ∧ l=1) ∨ (k=34 ∧ j=2 ∧ l=17) := by
  have tab : ∀ k ∈ K, ∀ j ∈ J, ∀ l ∈ L, IsSquare (k*j*l) →
      possible m2 (-1) k j l = true →
      possible m3 (-1) k j l = true →
      possible m5 (-1) k j l = true →
      possible m17 (-1) k j l = true →
      (k=1 ∧ j=1 ∧ l=1) ∨ (k=34 ∧ j=2 ∧ l=17) := by decide +kernel
  exact tab k hk j hj l hl sq (sieve2 hk hj hl r) (sieve3 hk hj hl r) (sieve5 hk hj hl r) (sieve17 hk hj hl r)

end MagicSquareCircle289Twist.DNeg1
