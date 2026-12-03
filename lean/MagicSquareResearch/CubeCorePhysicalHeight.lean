import MagicSquareResearch.CubeCoreCongruence
import MagicSquareResearch.CubeCoreCofactors

/-! Cubic bounds on the original entries from the canonical cube core. -/

namespace MagicSquareCenter.CubeCore

/-- The core bound controls all physical roots with multiplier 24 and the
physical center root with multiplier 48. -/
theorem board_core_cubic_bounds {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {C : ℕ}
    (lines : Lines g s) (prim : Primitive g) (inj : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j)) (cap : ∀ i j, residual (root g) i j ≤ C) :
    (∀ i j, 24 * (g i j).toNat.sqrt ≤ C^3) ∧ 48 * (g 1 1).toNat.sqrt ≤ C^3 := by
  obtain ⟨e, he⟩ := (sq 1 1).2
  have normal := ((lines_iff g s).mp lines).2
  rw [he] at normal
  have data := board_data (normal ▸ prim) (normal ▸ inj) (normal ▸ sq)
  rw [← normal] at data
  obtain ⟨fac, dp, ep, dg, eg, od, oe, rows, cols, minor⟩ := data
  obtain ⟨dvd_nw, row_co, col_co⟩ := board_nw_minor_dvd_576 lines prim inj sq
  obtain ⟨all, mid⟩ := CubeCoreMinors.scaled_joint_factors_le_core_square (q := 24)
    fac dp ep dg eg od oe rows cols minor cap dvd_nw row_co col_co
  let h := root g
  have transfer {n : ℕ} {i j : Fin 3} (joint : n * (row h i * col h j) ≤ C^2) :
      n * h i j ≤ C^3 := calc
    n * h i j = n * (row h i * col h j * residual h i j) :=
      congrArg (fun x : ℕ => n * x) (fac i j)
    _ = (n * (row h i * col h j)) * residual h i j := (Nat.mul_assoc _ _ _).symm
    _ ≤ C^2 * C := Nat.mul_le_mul joint (cap i j)
    _ = C^3 := by ring
  constructor
  · intro i j
    obtain ⟨r, t, pos⟩ := position_surjective i j
    have bound : 24 * root g r t ≤ C^3 := transfer (all r t)
    simpa only [root, value, pos] using bound
  · have bound : 48 * root g 1 1 ≤ C^3 := transfer mid
    exact bound

#print axioms board_core_cubic_bounds

end MagicSquareCenter.CubeCore
