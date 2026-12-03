import MagicSquareResearch.Descent195Halving
import MagicSquareResearch.EdgeJ01GridBridge
import MagicSquareResearch.Offsets

/-! Prime divisors of the reduced numerator in each of the four physical directions. -/
namespace MagicSquareCorner

open MagicSquareCenter MagicSquareSmoothOffset
open MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan

private theorem fixed_of_supported {w : ℚ} (P : PosSq (1+w)) (M : PosSq (1-w))
    (smooth : Smooth23 |w|.num.natAbs) : |w|=24/25 := by
  have nz : w≠0 := by
    rintro rfl
    have H := smooth 5 (by decide) (by norm_num)
    omega
  have A : PosSq (1+|w|) ∧ PosSq (1-|w|) := by
    rcases le_total 0 w with h|h
    · simpa only [abs_of_nonneg h] using And.intro P M
    · simpa only [abs_of_nonpos h,←sub_eq_add_neg,sub_neg_eq_add] using And.intro M P
  exact smooth_offset_eq (abs_pos.mpr nz) (by linarith only [A.2.1]) A.1.2 A.2.2 smooth

/-- Excluding the two normalized edge offsets is enough at this particular board. -/
theorem four_offset_large_prime_of_edge_exclusion {e : ℕ} {a b : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) (edges : ¬ (|(a:ℚ)/(e:ℚ)^2+(b:ℚ)/(e:ℚ)^2|=24/25 ∨
      |(a:ℚ)/(e:ℚ)^2-(b:ℚ)/(e:ℚ)^2|=24/25)) (k : Fin 4) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧ p ∣ |(directions a b k:ℚ)/(e:ℚ)^2|.num.natAbs := by
  let A : ℚ := a/(e:ℚ)^2
  let B : ℚ := b/(e:ℚ)^2
  have box : Box A B := box_of_grid he sq
  have corners := grid_corner_numerators MagicSquareDescent195.cremona195 he inj sq
  have pos (i j : ℤ) (hi : -1 ≤ i ∧ i ≤ 1) (hj : -1 ≤ j ∧ j ≤ 1) :=
    box i j hi.1 hi.2 hj.1 hj.2
  have edge_s : ¬Smooth23 |A+B|.num.natAbs := by
    intro sm
    apply edges
    apply Or.inl
    apply fixed_of_supported _ _ sm
    · convert pos 1 1 (by decide) (by decide) using 1 <;> push_cast <;> ring
    · convert pos (-1) (-1) (by decide) (by decide) using 1 <;> push_cast <;> ring
  have edge_d : ¬Smooth23 |A-B|.num.natAbs := by
    intro sm
    apply edges
    apply Or.inr
    apply fixed_of_supported _ _ sm
    · convert pos 1 (-1) (by decide) (by decide) using 1 <;> push_cast <;> ring
    · convert pos (-1) 1 (by decide) (by decide) using 1 <;> push_cast <;> ring
  have bad : ¬Smooth23 |(directions a b k:ℚ)/(e:ℚ)^2|.num.natAbs := by
    fin_cases k
    · exact corners.1
    · exact corners.2
    · simpa [directions,add_div,A,B] using edge_s
    · simpa [directions,sub_div,A,B] using edge_d
  by_contra! no
  apply bad
  intro p prime divides
  have small : p<5 := by by_contra! h; exact no p prime h divides
  have lo := prime.two_le
  have ne4 : p ≠ 4 := by
    rintro rfl
    exact (by decide : ¬Nat.Prime 4) prime
  omega

/-- At every center, each reduced absolute offset numerator has a prime
factor at least five. The single external input is the classical 24/25
edge-lift collision theorem. -/
theorem four_offset_large_prime (lifts : EdgeLiftCollision) {e : ℕ} {a b : ℤ} (he : 0<e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) (k : Fin 4) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧ p ∣ |(directions a b k:ℚ)/(e:ℚ)^2|.num.natAbs := by
  exact four_offset_large_prime_of_edge_exclusion he inj sq (centered_edge_excluded lifts he inj sq) k

#print axioms four_offset_large_prime_of_edge_exclusion
#print axioms four_offset_large_prime
end MagicSquareCorner
