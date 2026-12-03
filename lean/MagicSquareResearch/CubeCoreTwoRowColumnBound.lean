import MagicSquareResearch.CubeCoreCongruence
import MagicSquareResearch.CubeCoreCofactors

/-! Column bounds using only the first two rows of the canonical cube core. -/

namespace MagicSquareCenter.CubeCore

/-- Only the six core entries in rows 0 and 1 are bounded by the hypothesis.
The column bounds retain the third row's content, and the middle column has
an additional factor of two in the squared estimate. -/
theorem board_two_row_column_bounds {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {B : ℕ}
    (lines : Lines g s) (prim : Primitive g) (inj : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (cap : ∀ i j, i ≠ 2 → residual (root g) i j ≤ B) :
    let h := root g
    (∀ j, 24 * (row h 2 * col h j) ≤ B^2) ∧
    (∀ j, 24 * col h j ≤ B^2) ∧
    (∀ i j, i ≠ 2 → 24 * (col h j * residual h i j) ≤ B^3) ∧
    2 * (24 * (row h 2 * col h 1))^2 ≤ B^4 := by
  obtain ⟨e, he⟩ := (sq 1 1).2
  have normal := ((lines_iff g s).mp lines).2
  rw [he] at normal
  have data := board_data (normal ▸ prim) (normal ▸ inj) (normal ▸ sq)
  rw [← normal] at data
  obtain ⟨fac, dp, ep, dg, eg, od, oe, rows, cols, minor⟩ := data
  obtain ⟨dvd_nw, row_co, col_co⟩ := board_nw_minor_dvd_576 lines prim inj sq
  obtain ⟨joint, mid⟩ := CubeCoreMinors.scaled_last_row_factors_le_core_square (q := 24)
    fac dp ep dg eg od oe rows cols minor (fun j => cap 0 j (by decide))
    (fun j => cap 1 j (by decide)) dvd_nw row_co col_co
  let h := root g
  have col_bound (j : Fin 3) : 24 * col h j ≤ B^2 := calc
    _ ≤ 24 * (row h 2 * col h j) :=
      Nat.mul_le_mul_left 24 (le_mul_of_one_le_left (Nat.zero_le _) (dp 2))
    _ ≤ _ := joint j
  refine ⟨joint, col_bound, ?_, mid⟩
  intro i j hi
  calc
    24 * (col h j * residual h i j) = (24 * col h j) * residual h i j :=
      (Nat.mul_assoc _ _ _).symm
    _ ≤ B^2 * B := Nat.mul_le_mul (col_bound j) (cap i j hi)
    _ = B^3 := by ring

#print axioms board_two_row_column_bounds

end MagicSquareCenter.CubeCore
