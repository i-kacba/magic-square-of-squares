import MagicSquareResearch.RankTwoGroup
import MagicSquareResearch.TwoDirectionCompositeExclusion

/-! The two-direction obstruction applied to actual four-column prime words. -/
namespace RankTwoGroup

open MagicSquareCenter ThreePrimeResidual

/-- Two nonempty normalized row types with distinct interior columns cannot
realize the four distinct nonzero magnitudes of a square. -/
theorem excluded_of_rows {ι : Type*} [Fintype ι] (R : Rows ι)
    {x y : Fin 4 → ℚ} {ox oy : Fin 4}
    (different : ox ≠ oy)
    (xRegular : ∀ j ≠ ox, |x j| = 1) (xInside : |x ox| < 1)
    (yRegular : ∀ j ≠ oy, |y j| = 1) (yInside : |y oy| < 1)
    (xPresent : ∃ i, R.row i = x ∨ R.row i = -x)
    (yPresent : ∃ i, R.row i = y ∨ R.row i = -y)
    (cover : ∀ i, R.row i = x ∨ R.row i = -x ∨ R.row i = y ∨ R.row i = -y)
    {a b : ℤ} (fit : ∀ j, |offset (R.word Finset.univ j)| = |directions a b j|)
    (nonzero : ∀ j, directions a b j ≠ 0)
    (distinct : Function.Injective (fun j => |directions a b j|)) : False := by
  obtain ⟨P, Q, hp, hq, cop, words⟩ :=
    blocks_of_rows R different xRegular xInside yRegular yInside xPresent yPresent cover
  exact TwoDirectionComposite.excluded P Q cop (by simpa only [hp, hq] using different)
    (fun j => by simpa only [words j] using fit j) nonzero distinct

#print axioms excluded_of_rows

end RankTwoGroup
