import MagicSquareResearch.ThreePrimePhysicalNamed

/-! Passage from the two unordered physical pairs to signed named columns. -/

namespace ThreePrimeResidual.MagicNumbers
open MagicSquareCenter

/-- Either order of the diagonal pair and either order of the axial pair
give an integer layout of the four named columns. -/
theorem layout_of_fits {w : Fin 4 → G} {x y : ℤ}
    (fit : Physical.Fits w x y) :
    Layout (offset (w 0)) (offset (w 1)) (offset (w 2)) (offset (w 3)) := by
  let a := offset (w 0)
  let b := offset (w 1)
  let c := offset (w 2)
  let d := offset (w 3)
  have orient {u v : ℤ} (ha : |u|=|a|) (hb : |v|=|b|)
      (hc : SamePair |c| |d| |u+v| |u-v|) : Layout a b c d := by
    rcases hc with ⟨hc,hd⟩|⟨hc,hd⟩
    · exact ⟨u,v,abs_eq_abs.mp ha,abs_eq_abs.mp hb,abs_eq_abs.mp hc,abs_eq_abs.mp hd⟩
    · refine ⟨u,-v,abs_eq_abs.mp ha,abs_eq_abs.mp (by simpa only [abs_neg] using hb),?_,?_⟩
      · exact abs_eq_abs.mp (by simpa only [sub_eq_add_neg] using hc)
      · exact abs_eq_abs.mp (by simpa only [sub_neg_eq_add] using hd)
  rcases fit.1 with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact orient ha.symm hb.symm fit.2
  · exact orient ha.symm hb.symm (by simpa only [add_comm y x,abs_sub_comm y x] using fit.2)

private def dirs (x y : ℤ) : Fin 4 → ℤ := ![x,y,x+y,x-y]

/-- A distinct grid has four nonzero, pairwise distinct absolute offsets. -/
theorem magnitudes_of_fits {w : Fin 4 → G} {m x y : ℤ}
    (distinct : (grid m x y).Injective2)
    (fit : Physical.Fits w x y) :
    (∀ j, offset (w j) ≠ 0) ∧ Function.Injective (fun j => |offset (w j)|) := by
  let plus : Fin 4 → Fin 3 × Fin 3 := ![(0,0),(0,2),(2,1),(1,2)]
  let minus : Fin 4 → Fin 3 × Fin 3 := ![(2,2),(2,0),(0,1),(1,0)]
  have p (j : Fin 4) : grid m x y (plus j).1 (plus j).2=m+dirs x y j := by
    fin_cases j <;> simp [grid,plus,dirs] <;> ring
  have n (j : Fin 4) : grid m x y (minus j).1 (minus j).2=m-dirs x y j := by
    fin_cases j <;> simp [grid,minus,dirs] <;> ring
  have pinj : Function.Injective plus := by decide
  have dis : ∀ i j, plus i ≠ minus j := by decide
  have notCenter : ∀ i, plus i ≠ (1,1) := by decide
  have same {A B : Fin 3 × Fin 3} (v : grid m x y A.1 A.2=grid m x y B.1 B.2) : A=B :=
    Prod.ext (distinct v).1 (distinct v).2
  have nonzero (i : Fin 4) : dirs x y i ≠ 0 := by
    intro hz
    exact notCenter i (same (by rw [p,hz]; simp [grid]))
  have absinj : Function.Injective fun j => |dirs x y j| := by
    intro i j ij
    rcases abs_eq_abs.mp ij with H|H
    · exact pinj (same (by rw [p,p,H]))
    · exact (dis i j (same (by rw [p,n,H,sub_eq_add_neg]))).elim
  have transfer (perm : Fin 4 → Fin 4) (ip : Function.Injective perm)
      (hp : ∀ j, |offset (w j)|=|dirs x y (perm j)|) :
      (∀ j, offset (w j) ≠ 0) ∧ Function.Injective (fun j => |offset (w j)|) := by
    constructor
    · intro j hz
      have h := hp j
      rw [hz,abs_zero] at h
      exact nonzero _ (abs_eq_zero.mp h.symm)
    · intro i j h
      apply ip (absinj _)
      change |dirs x y (perm i)| = |dirs x y (perm j)|
      exact (hp i).symm.trans (h.trans (hp j))
  rcases fit.1 with ⟨h0,h1⟩|⟨h0,h1⟩ <;> rcases fit.2 with ⟨h2,h3⟩|⟨h2,h3⟩
  · exact transfer (![0,1,2,3]) (by decide)
      (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3)
  · exact transfer (![0,1,3,2]) (by decide)
      (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3)
  · exact transfer (![1,0,2,3]) (by decide)
      (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3)
  · exact transfer (![1,0,3,2]) (by decide)
      (by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2 | exact h3)

#print axioms layout_of_fits
#print axioms magnitudes_of_fits
end ThreePrimeResidual.MagicNumbers

