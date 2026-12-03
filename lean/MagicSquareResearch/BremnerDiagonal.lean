import MagicSquareResearch.Rank5544BridgeConclusion
import MagicSquareResearch.GridCollisions

/-! The 5544/7225 exclusion in the two corner coordinates of every centered grid. -/
namespace MagicSquareRank5544

open MagicSquareCenter MagicSquareCorner

private theorem abs_first {u v : ℚ} (box : Box u v) : Box |u| v := by
  by_cases hu : 0 ≤ u
  · simpa only [abs_of_nonneg hu] using box
  · rw [abs_of_neg (lt_of_not_ge hu)]
    intro i j hi hi' hj hj'
    simpa using box (-i) j (by omega) (by omega) hj hj'

theorem bremner_corner_exclusion {u v : ℚ} (box : Box u v) (hu : u ≠ 0) (hv : v ≠ 0) :
    |u| ≠ 5544/7225 ∧ |v| ≠ 5544/7225 := by
  have swapped : Box v u := by
    intro i j hi hi' hj hj'
    simpa only [add_right_comm] using box j i hj hj' hi hi'
  exact ⟨fun h => corner5544_no_box hv (h ▸ abs_first box),
    fun h => corner5544_no_box hu (h ▸ abs_first swapped)⟩

theorem grid_excludes_bremner_diagonal {e : ℕ} {a b : ℤ} (he : 0 < e)
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    7225 * |a| ≠ 5544 * (e:ℤ)^2 ∧ 7225 * |b| ≠ 5544 * (e:ℤ)^2 := by
  obtain ⟨ha,hb⟩ := (MagicSquareCollisions.distinct_iff sq).mp inj
  have er : (e:ℚ) ≠ 0 := by positivity
  have h := bremner_corner_exclusion (box_of_grid he sq)
    (div_ne_zero (by exact_mod_cast ha) (pow_ne_zero _ er))
    (div_ne_zero (by exact_mod_cast hb) (pow_ne_zero _ er))
  have lift (d : ℤ) (eq : 7225 * |d| = 5544 * (e:ℤ)^2) :
      |(d:ℚ)/(e:ℚ)^2| = 5544/7225 := by
    have q : 7225 * |(d:ℚ)| = 5544 * (e:ℚ)^2 := by exact_mod_cast eq
    rw [abs_div,abs_of_nonneg (sq_nonneg (e:ℚ))]
    field_simp
    linarith only [q]
  exact ⟨fun e => h.1 (lift a e),fun e => h.2 (lift b e)⟩

#print axioms bremner_corner_exclusion
#print axioms grid_excludes_bremner_diagonal
end MagicSquareRank5544
