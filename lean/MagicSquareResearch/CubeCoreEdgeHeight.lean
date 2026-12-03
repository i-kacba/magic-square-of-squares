import MagicSquareResearch.CubeCorePhysicalHeight
import MagicSquareResearch.CubeCoreTwoRowHeight
import MagicSquareResearch.EdgeQuarticSixPrimeHeight

/-! A lower bound for a residual root at the normalized edge of absolute value 24/25. -/
namespace MagicSquareCenter.EdgePole

/-- The reduced core of a primitive board with absolute edge 24/25
contains an entry of at least 78,297,353. -/
theorem edge_core_entry_lower_bound {g : Fin 3 → Fin 3 → ℤ}
    {s : ℤ} {e : ℕ} {u w : ℤ} (lines : Lines g s) (center : g 1 1 = (e:ℤ)^2)
    (prim : Primitive g) (inj : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (pair : EdgePair (g 0 0 - g 1 1) (g 0 2 - g 1 1) u w)
    (fixed : |normalizedCorner e u| = 24/25) :
    ∃ i j, 78297353 ≤ CubeCore.residual (CubeCore.root g) i j := by
  by_contra! h
  have cap (i j) : CubeCore.residual (CubeCore.root g) i j ≤ 78297352 :=
    Nat.le_of_lt_succ (h i j)
  have bound := (CubeCore.board_core_cubic_bounds lines prim inj sq cap).2
  have cast : g 1 1 = ((e^2 : ℕ) : ℤ) := by simpa using center
  rw [cast,Int.toNat_natCast,Nat.sqrt_eq'] at bound
  have height := quartic_six_prime_height_of_board lines center inj sq pair fixed
  omega

/-- The first two arithmetic rows alone contain a large residual entry. -/
theorem edge_first_two_rows_lower_bound {g : Fin 3 → Fin 3 → ℤ}
    {s : ℤ} {e : ℕ} {u w : ℤ} (lines : Lines g s) (center : g 1 1 = (e:ℤ)^2)
    (prim : Primitive g) (inj : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (pair : EdgePair (g 0 0 - g 1 1) (g 0 2 - g 1 1) u w)
    (fixed : |normalizedCorner e u| = 24/25) :
    ∃ i j, i ≠ 2 ∧ 18486 ≤ CubeCore.residual (CubeCore.root g) i j := by
  by_contra! h
  have cap (i j) (hi : i≠2) : CubeCore.residual (CubeCore.root g) i j ≤ 18485 :=
    Nat.le_of_lt_succ (h i j hi)
  have upper := (CubeCore.board_height_of_two_core_rows lines center prim inj sq cap).1
  have lower := Nat.pow_le_pow_left (quartic_six_prime_height_of_board lines center inj sq pair fixed) 2
  norm_num at upper lower
  omega

#print axioms edge_first_two_rows_lower_bound
#print axioms edge_core_entry_lower_bound
end MagicSquareCenter.EdgePole
