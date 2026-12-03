import MagicSquareResearch.CyclicRotation
import MagicSquareResearch.Offsets

/-! Link the cyclic projection obstruction to the exact upstream problem. -/

namespace MagicSquareCenter.Cyclic

open MagicSquareCenter.Rotation

/-- One cyclic family supplies the four signed offsets after a common
projection. The projection vector may absorb the center scale and rotation. -/
def HasCyclicProjection (a b : ℤ) : Prop :=
  ∃ (u : Point) (n : Fin 4 → ℕ) (order : Equiv.Perm (Fin 4))
    (neg : Fin 4 → Bool) (q : Point),
    normSq u=1 ∧ n 0 < n 1 ∧ n 1 < n 2 ∧ n 2 < n 3 ∧ q ≠ (0,0) ∧
    ∀ i, project q (phasePower u (n i)) =
      (if neg i then -1 else 1 : ℚ)*(directions a b (order i) : ℚ)

theorem no_cyclic_projection_of_distinct {a b : ℤ}
    (hd : Function.Injective (fun i => |directions a b i|)) : ¬ HasCyclicProjection a b := by
  rintro ⟨u,n,order,neg,q,hu,h01,h12,h23,hq,val⟩
  have ab (i : Fin 4) : |project q (phasePower u (n i))| = ((|directions a b (order i)| : ℤ) : ℚ) := by
    rw [val]
    cases hi : neg i <;> simp
  have distinct : Function.Injective (fun i => |project q (phasePower u (n i))|) := by
    intro i j eq
    change |project q (phasePower u (n i))| = |project q (phasePower u (n j))| at eq
    rw [ab,ab] at eq
    apply order.injective
    apply hd
    exact_mod_cast eq
  let row (second : Bool) (i : Fin 4) : ℤ :=
    (if second then ![1,-1,0,-1] else ![1,1,-1,0]) i
  have cancel (t : Bool) (i : Fin 4) :
      (layoutRow t order neg i:ℚ)*project q (phasePower u (n i)) =
      (row t (order i):ℚ)*(directions a b (order i):ℚ) := by
    rw [val]
    cases h : neg i <;> simp [layoutRow,row,h]
  have zero (t : Bool) : (∑ i, (layoutRow t order neg i:ℚ)*project q (phasePower u (n i))) = 0 := by
    simp_rw [cancel]
    rw [Equiv.sum_comp order (fun j => (row t j:ℚ)*(directions a b j:ℚ))]
    cases t <;> simp [row,directions,Fin.sum_univ_succ]
    ring
  exact signed_cyclic_layout_excluded u hu n h01 h12 h23 order neg q hq distinct ⟨zero false,zero true⟩

theorem official_implies_noncyclic_offsets (w : type_of% @MagicSquares.exists_magic_square_squares) :
    ∃ (e : ℕ) (a b : ℤ), 0 < e ∧ Function.Injective (fun i => |directions a b i|) ∧
      (∀ i, Offset e |directions a b i|) ∧ ¬ HasCyclicProjection a b := by
  obtain ⟨e,a,b,he,hd,hs⟩ := official_iff_offsets.mp w
  exact ⟨e,a,b,he,hd,hs,no_cyclic_projection_of_distinct hd⟩

#print axioms no_cyclic_projection_of_distinct
#print axioms official_implies_noncyclic_offsets

end MagicSquareCenter.Cyclic
