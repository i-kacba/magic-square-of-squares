import Mathlib.Algebra.Group.Even
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The six marked abscissae in the untwisted cubic of a normalized square grid. -/

namespace ForcedCubicPoints

variable {R : Type*} [CommRing R]

private def step (i : Fin 3) : R := ![-1, 0, 1] i

/-- The nine normalized entries, indexed by the two step coefficients. -/
def gridEntry (u v : R) (p : Fin 3 × Fin 3) : R :=
  1 + step p.1 * u + step p.2 * v

def cubic (u x : R) : R := (x ^ 2 - 1) * (x - 1 - u)

def markedX (u v : R) (i : Fin 6) : R := ![0, u, v, -v, u - v, u + v] i

def HasMarkedPoints (u v : R) : Prop :=
  ∀ i : Fin 6, ∃ y : R, y ^ 2 = cubic u (markedX u v i)

private theorem square_cubic_of_factors {u x a b c : R} (h : cubic u x = a * b * c)
    (ha : IsSquare a) (hb : IsSquare b) (hc : IsSquare c) : IsSquare (cubic u x) := by
  rw [h]
  exact (ha.mul hb).mul hc

theorem six_marked_abscissae {u v : R}
    (h : ∀ p, IsSquare (gridEntry u v p)) : HasMarkedPoints u v := by
  have h0 : IsSquare (1 : R) := IsSquare.one
  have huPlus : IsSquare (1 + u) := by simpa [gridEntry, step] using h (2, 1)
  have huMinus : IsSquare (1 - u) := by simpa [gridEntry, step, sub_eq_add_neg] using h (0, 1)
  have hvPlus : IsSquare (1 + v) := by simpa [gridEntry, step] using h (1, 2)
  have hvMinus : IsSquare (1 - v) := by simpa [gridEntry, step, sub_eq_add_neg] using h (1, 0)
  have hMinusMinus : IsSquare (1 - u - v) := by
    simpa [gridEntry, step, sub_eq_add_neg] using h (0, 0)
  have hMinusPlus : IsSquare (1 - u + v) := by
    simpa [gridEntry, step, sub_eq_add_neg] using h (0, 2)
  have hPlusMinus : IsSquare (1 + u - v) := by
    simpa [gridEntry, step, sub_eq_add_neg] using h (2, 0)
  have hPlusPlus : IsSquare (1 + u + v) := by simpa [gridEntry, step] using h (2, 2)
  intro i
  suffices IsSquare (cubic u (markedX u v i)) by
    obtain ⟨y, hy⟩ := this
    exact ⟨y, by simpa [pow_two] using hy.symm⟩
  fin_cases i
  · exact square_cubic_of_factors (by simp [cubic, markedX, add_comm]) h0 h0 huPlus
  · exact square_cubic_of_factors (by simp [cubic, markedX]; ring) huMinus huPlus h0
  · exact square_cubic_of_factors (by simp [cubic, markedX]; ring) hvMinus hvPlus hPlusMinus
  · exact square_cubic_of_factors (by simp [cubic, markedX]; ring) hvPlus hvMinus hPlusPlus
  · exact square_cubic_of_factors (by simp [cubic, markedX]; ring) hMinusPlus hPlusMinus hvPlus
  · exact square_cubic_of_factors (by simp [cubic, markedX]; ring) hMinusMinus hPlusPlus hvMinus

private theorem gridEntry_neg_left (u v : R) (p : Fin 3 × Fin 3) :
    gridEntry (-u) v p = gridEntry u v (p.1.rev, p.2) := by
  obtain ⟨i, j⟩ := p
  fin_cases i <;> simp [gridEntry, step, Fin.rev]

private theorem gridEntry_swap (u v : R) (p : Fin 3 × Fin 3) :
    gridEntry v u p = gridEntry u v (p.2, p.1) := by
  unfold gridEntry
  ring

theorem four_siblings {u v : R} (h : ∀ p, IsSquare (gridEntry u v p)) :
    HasMarkedPoints u v ∧ HasMarkedPoints (-u) v ∧
      HasMarkedPoints v u ∧ HasMarkedPoints (-v) u := by
  have hneg {a b : R} (hs : ∀ p, IsSquare (gridEntry a b p)) (p : Fin 3 × Fin 3) :
      IsSquare (gridEntry (-a) b p) := gridEntry_neg_left a b p ▸ hs (p.1.rev, p.2)
  have hswap (p : Fin 3 × Fin 3) : IsSquare (gridEntry v u p) :=
    gridEntry_swap u v p ▸ h (p.2, p.1)
  exact ⟨six_marked_abscissae h, six_marked_abscissae (hneg h),
    six_marked_abscissae hswap, six_marked_abscissae (hneg hswap)⟩

private def markedCell (i : Fin 6) : Fin 3 × Fin 3 :=
  ![(1, 1), (2, 1), (1, 2), (1, 0), (2, 0), (2, 2)] i

private theorem markedCell_injective : Function.Injective markedCell := by decide

private theorem gridEntry_markedCell (u v : R) (i : Fin 6) :
    gridEntry u v (markedCell i) = 1 + markedX u v i := by
  fin_cases i <;> simp [gridEntry, step, markedCell, markedX, sub_eq_add_neg] <;> ring

/-- Distinct grid entries make the six marked abscissae distinct. -/
theorem markedX_injective_of_grid {u v : R} (h : Function.Injective (gridEntry u v)) :
    Function.Injective (markedX u v) := by
  intro i j hij
  apply markedCell_injective
  apply h
  rw [gridEntry_markedCell, gridEntry_markedCell, hij]

theorem four_siblings_injective {u v : R} (h : Function.Injective (gridEntry u v)) :
    Function.Injective (markedX u v) ∧ Function.Injective (markedX (-u) v) ∧
      Function.Injective (markedX v u) ∧ Function.Injective (markedX (-v) u) := by
  have hneg {a b : R} (ha : Function.Injective (gridEntry a b)) :
      Function.Injective (gridEntry (-a) b) := by
    intro p q hpq
    rw [gridEntry_neg_left, gridEntry_neg_left] at hpq
    have hh := ha hpq
    have hi : p.1.rev = q.1.rev := congrArg Prod.fst hh
    have hj := congrArg Prod.snd hh
    exact Prod.ext (Fin.rev_injective hi) hj
  have hswap : Function.Injective (gridEntry v u) := by
    intro p q hpq
    rw [gridEntry_swap u v p, gridEntry_swap u v q] at hpq
    have hh := h hpq
    exact Prod.ext (congrArg Prod.snd hh) (congrArg Prod.fst hh)
  exact ⟨markedX_injective_of_grid h, markedX_injective_of_grid (hneg h),
    markedX_injective_of_grid hswap, markedX_injective_of_grid (hneg hswap)⟩

/-- The exact abscissa collision conditions, even without the grid's square hypotheses. -/
theorem markedX_injective_iff {u v : ℚ} :
    Function.Injective (markedX u v) ↔
      u ≠ 0 ∧ v ≠ 0 ∧ u ≠ v ∧ u ≠ -v ∧ u ≠ 2 * v ∧ u ≠ -(2 * v) := by
  constructor
  · intro h
    have hne (i j : Fin 6) (hij : i ≠ j) : markedX u v i ≠ markedX u v j :=
      fun he => hij (h he)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [markedX] using hne 1 0 (by decide)
    · simpa [markedX] using hne 2 0 (by decide)
    · simpa [markedX] using hne 1 2 (by decide)
    · simpa [markedX] using hne 1 3 (by decide)
    · intro hu
      exact hne 4 2 (by decide) (by simp [markedX, hu]; ring)
    · intro hu
      exact hne 5 3 (by decide) (by simp [markedX, hu]; ring)
  · rintro ⟨hu, hv, huv, huv', huvv, huvv'⟩ i j he
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals
      simp [markedX] at he
      exfalso
      first
      | exact hu (by linarith only [he])
      | exact hv (by linarith only [he])
      | exact huv (by linarith only [he])
      | exact huv' (by linarith only [he])
      | exact huvv (by linarith only [he])
      | exact huvv' (by linarith only [he])

#print axioms six_marked_abscissae
#print axioms four_siblings
#print axioms markedX_injective_of_grid
#print axioms four_siblings_injective
#print axioms markedX_injective_iff

end ForcedCubicPoints
