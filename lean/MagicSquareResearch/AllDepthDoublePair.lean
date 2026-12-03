import MagicSquareResearch.AllDepthDoublePairRows
import MagicSquareResearch.BinaryDepthPhase
import MagicSquareResearch.SquarefreeDoublePairPhysical

/-! A signed double-pair relation forces binary indices at every depth. -/
namespace MagicSquareCenter.AllDepthDoublePair

open ThreePrimeResidual GaussianWords GlobalQuartet PhaseRelations SquarefreeDoublePair
open BinaryDepthPhase

private def magnitude (j : Fin 4) : ℤ := if j.val < 2 then 1 else 2

private theorem signed_magnitude (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) (j : Fin 4) :
    exponent σ sg j = magnitude (σ j) ∨ exponent σ sg j = -magnitude (σ j) := by
  by_cases positive : sg j <;> by_cases small : (σ j).val < 2 <;>
    simp [exponent, magnitude, signInt, small, positive]

private theorem exponent_cases (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) (j : Fin 4) :
    exponent σ sg j = 1 ∨ exponent σ sg j = -1 ∨
      exponent σ sg j = 2 ∨ exponent σ sg j = -2 := by
  rcases signed_magnitude σ sg j with E | E <;>
    by_cases small : (σ j).val < 2 <;> simp [E, magnitude, small]

private theorem coefficient_nonzero (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) (j : Fin 4) :
    exponent σ sg j ≠ 0 := by
  rcases exponent_cases σ sg j with E | E | E | E <;> rw [E] <;> decide

/-- The parity of the sum is unchanged when the two light and two heavy
coefficients are signed and permuted. -/
theorem signed_double_pair_clears (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) (t : Fin 4) :
    ClearsSigns (exponent σ sg) t := by
  let c := exponent σ sg
  have D : (2 : ℤ) ∣ ∑ j, (c j - magnitude (σ j)) := by
    apply Finset.dvd_sum
    intro j _
    rcases signed_magnitude σ sg j with E | E
    · change (2 : ℤ) ∣ exponent σ sg j - magnitude (σ j)
      rw [E, sub_self]
      exact dvd_zero _
    · change (2 : ℤ) ∣ exponent σ sg j - magnitude (σ j)
      rw [E, show -magnitude (σ j) - magnitude (σ j) = 2 * (-magnitude (σ j)) by ring]
      exact dvd_mul_right _ _
  have M : (∑ j, magnitude (σ j)) = 6 := by
    exact (Equiv.sum_comp σ magnitude).trans (by decide)
  rw [Finset.sum_sub_distrib, M] at D
  have even : (2 : ℤ) ∣ ∑ j, c j := by
    simpa only [sub_add_cancel] using dvd_add D (show (2 : ℤ) ∣ 6 by decide)
  constructor
  · change exponent σ sg t ∣ ∑ j, c j
    rcases exponent_cases σ sg t with E | E | E | E <;> rw [E]
    · exact one_dvd _
    · rw [neg_dvd]
      exact one_dvd _
    · exact even
    · simpa only [neg_dvd] using even
  · intro j _
    change exponent σ sg t ∣ 2 * c j
    have d : (2 : ℤ) ∣ 2 * c j := dvd_mul_right _ _
    rcases exponent_cases σ sg t with E | E | E | E <;> rw [E]
    · exact one_dvd _
    · rw [neg_dvd]
      exact one_dvd _
    · exact d
    · simpa only [neg_dvd] using d

/-- This criterion also applies to normals of other shapes. A coefficient
can clear its possible exceptional entry by sign divisibility or by being
coprime to the corresponding prime depth. -/
theorem not_mem_kernel_of_arithmetic (H : MixedGenusTwo.DiskUniqueness)
    {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i : ℕ)) (bound : ∀ i j, idx i j ≤ 2 * e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j|)
    (c : Fin 4 → ℤ) (cn : c ≠ 0)
    (clear : ∀ (i : e.primeFactors) t, |weight (e.factorization i) (idx i t)| ≠ 1 → c t ≠ 0 ∧
      (ClearsSigns c t ∨ IsCoprime (c t) (e.factorization i : ℤ))) :
    (fun j => (c j : ℚ)) ∉ LinearMap.ker (valuationMatrix e idx).mulVecLin := by
  intro K
  let M := valuationMatrix e idx
  have B : BinaryIndices e idx := by
    intro i
    have row : (∑ j, weight (e.factorization i) (idx i j) * (c j : ℚ)) = 0 :=
      congrFun (LinearMap.mem_ker.mp K) i
    exact binary_row (depth_pos he i) (idx i) c (row_extremal he prim sq π idx norm bound fit i)
      row (clear i)
  have rank := BinaryDepthPhase.rank_four_of_disk_uniqueness H he prim distinct sq π idx norm bound fit B
  have dim := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  change M.rank + Module.finrank ℚ (LinearMap.ker M.mulVecLin) = Module.finrank ℚ (Fin 4 → ℚ) at dim
  rw [Module.finrank_pi, Fintype.card_fin] at dim
  change M.rank = 4 at rank
  have bot : LinearMap.ker M.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  change (fun j => (c j : ℚ)) ∈ LinearMap.ker M.mulVecLin at K
  rw [bot, Submodule.mem_bot] at K
  exact SquarefreeResidualProfiles.cast_ne_zero cn K

theorem signed_double_pair_not_mem_kernel (H : MixedGenusTwo.DiskUniqueness)
    {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i : ℕ)) (bound : ∀ i j, idx i j ≤ 2 * e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j|)
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) :
    coefficient σ sg ∉ LinearMap.ker (valuationMatrix e idx).mulVecLin := by
  rw [←cast_exponent]
  exact not_mem_kernel_of_arithmetic H he prim distinct sq π idx norm bound fit (exponent σ sg)
    (fun E => coefficient_nonzero σ sg 0 (congrFun E 0))
    (fun _ t _ => ⟨coefficient_nonzero σ sg t, Or.inl (signed_double_pair_clears σ sg t)⟩)

#print axioms signed_double_pair_clears
#print axioms not_mem_kernel_of_arithmetic
#print axioms signed_double_pair_not_mem_kernel

end MagicSquareCenter.AllDepthDoublePair
