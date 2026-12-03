import MagicSquareResearch.CubeCoreBoard
import MagicSquareResearch.CubeCoreMinors

/-! Effective height and uniqueness for the labeled core of a primitive magic square. -/
namespace MagicSquareCenter.CubeCore

private theorem centered_grid {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (sq : ∀ i j, PositiveSquare (g i j)) :
    ∃ (e : ℕ) (a b : ℤ), g = grid ((e:ℤ)^2) a b := by
  obtain ⟨e,he⟩ := (sq 1 1).2
  exact ⟨e,_,_,he ▸ ((lines_iff g s).mp lines).2⟩

/-- Each of the original nine roots is at most the fifth power of the labeled core bound. -/
theorem board_root_le_core_fifth {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {C : ℕ}
    (lines : Lines g s) (prim : Primitive g) (inj : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j)) (cap : ∀ i j, residual (root g) i j ≤ C) :
    ∀ i j, (g i j).toNat.sqrt ≤ C^5 := by
  obtain ⟨e,a,b,rfl⟩ := centered_grid lines sq
  obtain ⟨fac,dp,ep,dg,eg,od,oe,rows,cols,minor⟩ := board_data prim inj sq
  have bound := CubeCoreMinors.root_le_core_fifth fac dp ep dg eg od oe rows cols minor cap
  intro i j
  obtain ⟨r,t,pos⟩ := position_surjective i j
  simpa only [root,value,pos] using bound r t

/-- A common labeled core determines equality of the original primitive boards. -/
theorem board_eq_of_core_eq {g g' : Fin 3 → Fin 3 → ℤ} {s s' : ℤ}
    (lines : Lines g s) (prim : Primitive g) (inj : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (lines' : Lines g' s') (prim' : Primitive g') (inj' : g'.Injective2)
    (sq' : ∀ i j, PositiveSquare (g' i j))
    (same : residual (root g) = residual (root g')) : g = g' := by
  obtain ⟨e,a,b,rfl⟩ := centered_grid lines sq
  obtain ⟨e',a',b',rfl⟩ := centered_grid lines' sq'
  obtain ⟨fac,dp,ep,dg,eg,od,oe,rows,cols,minor⟩ := board_data prim inj sq
  obtain ⟨fac',dp',ep',dg',eg',od',oe',rows',cols',_⟩ := board_data prim' inj' sq'
  rw [←same] at fac'
  obtain ⟨_,_,rh⟩ := CubeCoreMinors.reconstruction_unique fac fac' dp dp' ep ep'
    dg dg' eg eg' od od' oe oe' rows rows' cols cols' minor
  funext i j
  obtain ⟨r,t,pos⟩ := position_surjective i j
  have eq := (root_sq sq r t).symm.trans ((congrArg (fun h : Fin 3 → Fin 3 → ℕ =>
    (h r t : ℤ)^2) rh).trans (root_sq sq' r t))
  simpa only [value,pos] using eq

#print axioms board_root_le_core_fifth
#print axioms board_eq_of_core_eq

end MagicSquareCenter.CubeCore
