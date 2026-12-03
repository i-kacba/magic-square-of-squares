import MagicSquareResearch.Circle289Twist161P2
import MagicSquareResearch.Circle289Twist161P3
import MagicSquareResearch.Circle289Twist161P5
import MagicSquareResearch.Circle289Twist161P7
import MagicSquareResearch.Circle289Twist161P17
import MagicSquareResearch.Circle289Twist161P23

/-! Intersection of the local images for this twist. -/
namespace MagicSquareCircle289Twist.D161

theorem rows {k j l : ℕ} (hk : k ∈ K) (hj : j ∈ J) (hl : l ∈ L)
    (sq : IsSquare (k*j*l)) (r : IntegralRow (161) k j l) : (k=1 ∧ j=1 ∧ l=1) ∨ (k=161 ∧ j=161 ∧ l=1) := by
  have tab : ∀ k ∈ K, ∀ j ∈ J, ∀ l ∈ L, IsSquare (k*j*l) →
      possible m2 (161) k j l = true →
      possible m3 (161) k j l = true →
      possible m5 (161) k j l = true →
      possible m7 (161) k j l = true →
      possible m17 (161) k j l = true →
      possible m23 (161) k j l = true →
      (k=1 ∧ j=1 ∧ l=1) ∨ (k=161 ∧ j=161 ∧ l=1) := by decide +kernel
  exact tab k hk j hj l hl sq (sieve2 hk hj hl r) (sieve3 hk hj hl r) (sieve5 hk hj hl r) (sieve7 hk hj hl r) (sieve17 hk hj hl r) (sieve23 hk hj hl r)

end MagicSquareCircle289Twist.D161
