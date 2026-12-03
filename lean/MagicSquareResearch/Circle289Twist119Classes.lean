import MagicSquareResearch.Circle289Twist119P2
import MagicSquareResearch.Circle289Twist119P3
import MagicSquareResearch.Circle289Twist119P5
import MagicSquareResearch.Circle289Twist119P7
import MagicSquareResearch.Circle289Twist119P17

/-! Intersection of the local images for this twist. -/
namespace MagicSquareCircle289Twist.D119

theorem rows {k j l : ℕ} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)
    (sq : IsSquare (k*j*l)) (r : IntegralRow (119) k j l) : (k=1 ∧ j=1 ∧ l=1) ∨ (k=119 ∧ j=119 ∧ l=1) := by
  have tab : ∀ k ∈ K, ∀ j ∈ J, ∀ l ∈ L, IsSquare (k*j*l) →
      possible m2 (119) k j l = true →
      possible m3 (119) k j l = true →
      possible m5 (119) k j l = true →
      possible m7 (119) k j l = true →
      possible m17 (119) k j l = true →
      (k=1 ∧ j=1 ∧ l=1) ∨ (k=119 ∧ j=119 ∧ l=1) := by decide +kernel
  exact tab k hk j hj l hl sq (sieve2 hk hj hl r) (sieve3 hk hj hl r) (sieve5 hk hj hl r) (sieve7 hk hj hl r) (sieve17 hk hj hl r)

end MagicSquareCircle289Twist.D119
