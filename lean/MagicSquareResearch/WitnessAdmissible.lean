import MagicSquareResearch.Offsets
import MagicSquareResearch.Primitive
import MagicSquareResearch.WitnessOffsetEnumeration

/-! The finite search covers the signed corner parameters of a grid at a
specified center, including both orders of the corner offsets. -/

namespace MagicSquares.Witness

open MagicSquareCenter

private def coordinates (position : Fin 4 × Bool) : Fin 3 × Fin 3 :=
  if position.2 then ![(0, 0), (0, 2), (2, 1), (1, 2)] position.1
  else ![(2, 2), (2, 0), (0, 1), (1, 0)] position.1

private def displacement (a b : ℤ) (position : Fin 4 × Bool) : ℤ :=
  if position.2 then directions a b position.1 else -(directions a b position.1)

private theorem coordinates_injective : Function.Injective coordinates := by decide

private theorem grid_at_coordinates (m a b : ℤ) (position : Fin 4 × Bool) :
    grid m a b (coordinates position).1 (coordinates position).2 =
      m + displacement a b position := by
  obtain ⟨i, sign⟩ := position
  cases sign <;> fin_cases i <;>
    simp [grid, coordinates, displacement, directions] <;> ring

private theorem opposite_offset_of_pair {e : ℕ} (d : ℤ)
    (hplus : PositiveSquare ((e : ℤ)^2 + d))
    (hminus : PositiveSquare ((e : ℤ)^2 - d)) :
    IsOppositeOffset e d.natAbs := by
  obtain ⟨_, u, hu⟩ := hplus
  obtain ⟨_, v, hv⟩ := hminus
  rcases le_total 0 d with hd | hd
  · refine ⟨u, v, ?_, ?_⟩ <;> rw [Int.natCast_natAbs, abs_of_nonneg hd]
    exacts [hu.symm, hv.symm]
  · refine ⟨v, u, ?_, ?_⟩ <;> rw [Int.natCast_natAbs, abs_of_nonpos hd]
    · simpa only [sub_eq_add_neg] using hv.symm
    · simpa only [sub_neg_eq_add] using hu.symm

private theorem ordered_sums {a b : ℤ} (hab : a.natAbs < b.natAbs) :
    (a.natAbs + b.natAbs = (a + b).natAbs ∧ b.natAbs - a.natAbs = (a - b).natAbs) ∨
    (a.natAbs + b.natAbs = (a - b).natAbs ∧ b.natAbs - a.natAbs = (a + b).natAbs) := by
  have hlt : |a| < |b| := by
    rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
    exact_mod_cast hab
  have hsum : (↑(a.natAbs + b.natAbs) : ℤ) = |a| + |b| := by
    simp only [Nat.cast_add, Int.natCast_natAbs]
  have hdiff : (↑(b.natAbs - a.natAbs) : ℤ) = |b| - |a| := by
    rw [Nat.cast_sub hab.le, Int.natCast_natAbs, Int.natCast_natAbs]
  suffices h : (|a| + |b| = |a + b| ∧ |b| - |a| = |a - b|) ∨
      (|a| + |b| = |a - b| ∧ |b| - |a| = |a + b|) by
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · left
      exact ⟨Int.natCast_inj.mp (hsum.trans (h₁.trans (Int.natCast_natAbs _).symm)),
        Int.natCast_inj.mp (hdiff.trans (h₂.trans (Int.natCast_natAbs _).symm))⟩
    · right
      exact ⟨Int.natCast_inj.mp (hsum.trans (h₁.trans (Int.natCast_natAbs _).symm)),
        Int.natCast_inj.mp (hdiff.trans (h₂.trans (Int.natCast_natAbs _).symm))⟩
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb] at hlt ⊢
    left
    rw [abs_of_nonneg (by omega : 0 ≤ a + b), abs_of_nonpos (by omega : a - b ≤ 0)]
    exact ⟨rfl, by omega⟩
  · rw [abs_of_nonneg ha, abs_of_nonpos hb] at hlt ⊢
    right
    rw [abs_of_nonneg (by omega : 0 ≤ a - b), abs_of_nonpos (by omega : a + b ≤ 0)]
    constructor <;> omega
  · rw [abs_of_nonpos ha, abs_of_nonneg hb] at hlt ⊢
    right
    rw [abs_of_nonpos (by omega : a - b ≤ 0), abs_of_nonneg (by omega : 0 ≤ a + b)]
    constructor <;> omega
  · rw [abs_of_nonpos ha, abs_of_nonpos hb] at hlt ⊢
    left
    rw [abs_of_nonpos (by omega : a + b ≤ 0), abs_of_nonneg (by omega : 0 ≤ a - b)]
    constructor <;> omega

private theorem quartet_of_ordered_abs {e : ℕ} {a b : ℤ}
    (ha : 0 < a.natAbs) (hab : a.natAbs < b.natAbs)
    (hneSum : a.natAbs ≠ (a + b).natAbs) (hneDiff : a.natAbs ≠ (a - b).natAbs)
    (hA : IsOppositeOffset e a.natAbs) (hB : IsOppositeOffset e b.natAbs)
    (hSum : IsOppositeOffset e (a + b).natAbs)
    (hDiff : IsOppositeOffset e (a - b).natAbs) : NormalizedQuartet e := by
  rcases ordered_sums hab with ⟨hs, hd⟩ | ⟨hs, hd⟩
  · exact ⟨_, _, ha, hab, by omega, hA, hB, by rwa [hs], by rwa [hd]⟩
  · exact ⟨_, _, ha, hab, by omega, hA, hB, by rwa [hs], by rwa [hd]⟩

/-- Every admissible center has a normalized quartet at that same root. -/
theorem normalized_quartet_of_admissible {e : ℕ} (h : AdmissibleCenter e) :
    NormalizedQuartet e := by
  obtain ⟨a, b, _, hinj, hsq⟩ := h
  have same_value {i j : Fin 4 × Bool} (hd : displacement a b i = displacement a b j) :
      i = j := by
    have hg : grid ((e : ℤ)^2) a b (coordinates i).1 (coordinates i).2 =
        grid ((e : ℤ)^2) a b (coordinates j).1 (coordinates j).2 := by
      rw [grid_at_coordinates, grid_at_coordinates, hd]
    exact coordinates_injective (Prod.ext (hinj hg).1 (hinj hg).2)
  have unique : Function.Injective (fun i => (directions a b i).natAbs) := by
    intro i j h
    have habs : |directions a b i| = |directions a b j| := by
      simpa only [Int.natCast_natAbs] using congrArg (fun n : ℕ => (n : ℤ)) h
    rcases abs_eq_abs.mp habs with hd | hd
    · have eq : (i, true) = (j, true) := same_value (by simpa [displacement] using hd)
      exact congrArg Prod.fst eq
    · have eq : (i, true) = (j, false) := same_value (by simpa [displacement] using hd)
      cases (congrArg Prod.snd eq)
  have positive (i : Fin 4) : 0 < (directions a b i).natAbs := by
    apply Nat.pos_of_ne_zero
    intro h
    have hz := Int.natAbs_eq_zero.mp h
    have eq : (i, true) = (i, false) := same_value (by simp [displacement, hz])
    cases (congrArg Prod.snd eq)
  have pair (i : Fin 4) : IsOppositeOffset e (directions a b i).natAbs := by
    have hp := hsq (coordinates (i, true)).1 (coordinates (i, true)).2
    have hn := hsq (coordinates (i, false)).1 (coordinates (i, false)).2
    rw [grid_at_coordinates] at hp hn
    exact opposite_offset_of_pair _ (by simpa [displacement] using hp)
      (by simpa [displacement, sub_eq_add_neg] using hn)
  have distinct (i j : Fin 4) (h : i ≠ j) :
      (directions a b i).natAbs ≠ (directions a b j).natAbs := fun eq => h (unique eq)
  have hd : a.natAbs ≠ b.natAbs := distinct 0 1 (by decide)
  rcases lt_or_gt_of_ne hd with hab | hba
  · exact quartet_of_ordered_abs (positive 0) hab (distinct 0 2 (by decide))
      (distinct 0 3 (by decide)) (pair 0) (pair 1) (pair 2) (pair 3)
  · have hs : (b + a).natAbs = (a + b).natAbs := by rw [add_comm]
    have ht : (b - a).natAbs = (a - b).natAbs := by rw [← neg_sub, Int.natAbs_neg]
    exact quartet_of_ordered_abs (a := b) (b := a) (positive 1) hba
      (by rw [hs]; exact distinct 1 2 (by decide)) (by rw [ht]; exact distinct 1 3 (by decide))
      (pair 1) (pair 0) (by rw [hs]; exact pair 2) (by rw [ht]; exact pair 3)

theorem not_admissible_of_no_normalized_quartet {e : ℕ} (h : ¬ NormalizedQuartet e) :
    ¬ AdmissibleCenter e :=
  fun ha => h (normalized_quartet_of_admissible ha)

#print axioms normalized_quartet_of_admissible
#print axioms not_admissible_of_no_normalized_quartet

end MagicSquares.Witness
