import MagicSquareResearch.RankTwoGroupProduct
import MagicSquareResearch.TwoDirectionCompositeBlock

/-! A rank-two partition gives two blocks with their actual Gaussian columns. -/
namespace RankTwoGroup

open ThreePrimeResidual
open scoped BigOperators

noncomputable section

namespace Rows

variable {ι : Type*} [Fintype ι] (R : Rows ι)

def group (w : Fin 4 → ℚ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i => R.row i = w ∨ R.row i = -w)

@[simp] theorem mem_group {i : ι} {w : Fin 4 → ℚ} :
    i ∈ R.group w ↔ R.row i = w ∨ R.row i = -w := by
  classical
  simp [group]

private def groupBlock (w : Fin 4 → ℚ) (o : Fin 4)
    (present : ∃ i, R.row i = w ∨ R.row i = -w)
    (regular : ∀ j ≠ o, |w j| = 1) (inside : |w o| < 1) :
    TwoDirectionComposite.Block where
  generator := R.generator (R.group w) w
  word := R.word (R.group w)
  omitted := o
  primitive := R.primitive_generator (R.group w) w
  odd := R.odd_generator (R.group w) w
  large := by
    obtain ⟨i, hi⟩ := present
    exact R.large_generator w ⟨i, R.mem_group.mpr hi⟩
  norm_word := R.norm_word (R.group w) w
  extreme := fun _ hj => R.word_extreme (fun _ hi => R.mem_group.mp hi) (regular _ hj)
  exceptional_dvd := R.exceptional_dvd (fun _ hi => R.mem_group.mp hi) inside

end Rows

/-- Assemble the two actual blocks from their normalized row types.
Each group can have arbitrarily many prime factors and unrelated depths. -/
theorem blocks_of_rows {ι : Type*} [Fintype ι] (R : Rows ι)
    {x y : Fin 4 → ℚ} {ox oy : Fin 4}
    (different : ox ≠ oy)
    (xRegular : ∀ j ≠ ox, |x j| = 1) (xInside : |x ox| < 1)
    (yRegular : ∀ j ≠ oy, |y j| = 1) (yInside : |y oy| < 1)
    (xPresent : ∃ i, R.row i = x ∨ R.row i = -x)
    (yPresent : ∃ i, R.row i = y ∨ R.row i = -y)
    (cover : ∀ i, R.row i = x ∨ R.row i = -x ∨ R.row i = y ∨ R.row i = -y) :
    ∃ P Q : TwoDirectionComposite.Block,
      P.omitted = ox ∧ Q.omitted = oy ∧
      (normZ P.generator).natAbs.Coprime (normZ Q.generator).natAbs ∧
      ∀ j, R.word Finset.univ j = P.word j * Q.word j := by
  classical
  have disjoint : Disjoint (R.group x) (R.group y) := by
    apply Finset.disjoint_left.mpr
    intro i hx hy
    have X := R.row_abs (R.mem_group.mp hx) ox
    have Y := R.row_abs (R.mem_group.mp hy) ox
    have H := X.symm.trans (Y.trans (yRegular ox different))
    exact (lt_irrefl (1:ℚ)) (H ▸ xInside)
  have covers : R.group x ∪ R.group y = Finset.univ := by
    ext i
    simpa only [Finset.mem_union, R.mem_group, Finset.mem_univ, iff_true, or_assoc] using cover i
  let P := R.groupBlock x ox xPresent xRegular xInside
  let Q := R.groupBlock y oy yPresent yRegular yInside
  refine ⟨P, Q, rfl, rfl, R.coprime_generators x y disjoint, ?_⟩
  intro j
  change R.word Finset.univ j = R.word (R.group x) j * R.word (R.group y) j
  rw [← covers]
  exact Finset.prod_union disjoint

#print axioms blocks_of_rows

end
end RankTwoGroup
