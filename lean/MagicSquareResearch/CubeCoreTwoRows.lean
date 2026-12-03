import MagicSquareResearch.CubeCoreBoard
import MagicSquareResearch.DenominatorHeight

/-! Reconstruction from two ordered rows of the canonical cube core. -/

namespace MagicSquareCenter.CubeCore

private theorem nonzero_offsets {m a b : ℤ} (inj : (grid m a b).Injective2) :
    a≠0 ∧ b≠0 := by
  constructor
  · intro h
    have eq : grid m a b 0 0 = grid m a b 1 1 := by simp [grid,h]
    exact (by decide : (0:Fin 3)≠1) (inj eq).1
  · intro h
    have eq : grid m a b 0 2 = grid m a b 1 1 := by simp [grid,h]
    exact (by decide : (0:Fin 3)≠1) (inj eq).1

private theorem center_pos {e : ℕ} {a b : ℤ}
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) : 0<e := by
  have hp := (sq 1 1).1
  change 0<(e:ℤ)^2 at hp
  exact Nat.pos_of_ne_zero (fun z => by simp [z] at hp)

/-- Two common ordered rows of the canonical core determine both
normalized offsets of a centered primitive board. -/
theorem normalized_offsets_eq_of_first_two_core_rows {e f : ℕ} {a b a' b' : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (prim' : Primitive (grid ((f:ℤ)^2) a' b'))
    (inj' : (grid ((f:ℤ)^2) a' b').Injective2)
    (sq' : ∀ i j, PositiveSquare (grid ((f:ℤ)^2) a' b' i j))
    (same : ∀ j : Fin 3,
      residual (root (grid ((e:ℤ)^2) a b)) 0 j = residual (root (grid ((f:ℤ)^2) a' b')) 0 j ∧
      residual (root (grid ((e:ℤ)^2) a b)) 1 j = residual (root (grid ((f:ℤ)^2) a' b')) 1 j) :
    normalizedCorner e a=normalizedCorner f a' ∧ normalizedCorner e b=normalizedCorner f b' := by
  let m := (e:ℤ)^2
  let m' := (f:ℤ)^2
  let h := root (grid m a b)
  let h' := root (grid m' a' b')
  have cell (i j : Fin 3) : (h i j:ℤ)^2=m+axis i*a+axis j*b :=
    (root_sq sq i j).trans (value_grid _ _ _ i j)
  have cell' (i j : Fin 3) : (h' i j:ℤ)^2=m'+axis i*a'+axis j*b' :=
    (root_sq sq' i j).trans (value_grid _ _ _ i j)
  obtain ⟨fa,dp,_⟩ := board_data prim inj sq
  obtain ⟨fa',dp',_⟩ := board_data prim' inj' sq'
  have fac (i j : Fin 3) : h i j = row h i*col h j*residual h i j := fa i j
  have fac' (i j : Fin 3) : h' i j = row h' i*col h' j*residual h' i j := fa' i j
  let r := (row h 0:ℤ)^2*(row h' 1:ℤ)^2
  let s := (row h' 0:ℤ)^2*(row h 1:ℤ)^2
  have r0 : r≠0 := by
    dsimp only [r]
    have X : 0<row h 0 := dp 0
    have Y : 0<row h' 1 := dp' 1
    positivity
  have ax0 : axis (0:Fin 3) = -1 := by decide
  have ax1 : axis (1:Fin 3) = 0 := by decide
  have ax2 : axis (2:Fin 3) = 1 := by decide
  have cross (j : Fin 3) :
      r*(m'-a'+axis j*b')*(m+axis j*b) =
        s*(m-a+axis j*b)*(m'+axis j*b') := by
    have eq0 : residual h 0 j=residual h' 0 j := (same j).1
    have eq1 : residual h 1 j=residual h' 1 j := (same j).2
    have H : r*(h' 0 j:ℤ)^2*(h 1 j:ℤ)^2 =
        s*(h 0 j:ℤ)^2*(h' 1 j:ℤ)^2 := by
      dsimp only [r,s]
      simp only [fac,fac',Nat.cast_mul,mul_pow,eq0,eq1]
      ring
    rw [cell' 0 j,cell 1 j,cell 0 j,cell' 1 j,ax0,ax1] at H
    simpa only [neg_one_mul,←sub_eq_add_neg,zero_mul,add_zero] using H
  obtain ⟨a0,b0⟩ := nonzero_offsets inj
  have b'0 := (nonzero_offsets inj').2
  -- The second difference in the column coordinate isolates the
  -- coefficient of its square, so the two cross multipliers agree.
  have rs : r=s := by
    have P := cross 0
    have Q := cross 1
    have R := cross 2
    rw [ax0] at P
    rw [ax1] at Q
    rw [ax2] at R
    have F : (2*b*b')*(r-s)=0 := by linear_combination P+R-2*Q
    have B : (2:ℤ)*b*b'≠0 := mul_ne_zero (mul_ne_zero (by decide) b0) b'0
    exact sub_eq_zero.mp ((mul_eq_zero.mp F).resolve_left B)
  have linear (j : Fin 3) : a*(m'+axis j*b')=a'*(m+axis j*b) := by
    apply mul_left_cancel₀ r0
    have F := cross j
    rw [←rs] at F
    linear_combination F
  have am : a*m'=a'*m := by simpa only [ax1,zero_mul,add_zero] using linear 1
  have ab : a*b'=a'*b := by
    have L := linear 2
    rw [ax2,one_mul,one_mul] at L
    linear_combination L-am
  have bm : b*m'=b'*m := by
    apply mul_left_cancel₀ a0
    linear_combination b*am-m*ab
  have ep := center_pos sq
  have fp := center_pos sq'
  have norm {u v : ℤ} (H : u*m'=v*m) : normalizedCorner e u=normalizedCorner f v := by
    unfold normalizedCorner
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    dsimp only [m,m'] at H
    exact_mod_cast H
  exact ⟨norm am,norm bm⟩

private theorem centered_form {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (sq : ∀ i j, PositiveSquare (g i j)) :
    ∃ (e : ℕ) (a b : ℤ), g=grid ((e:ℤ)^2) a b := by
  obtain ⟨e,he⟩ := (sq 1 1).2
  exact ⟨e,_,_,he ▸ ((lines_iff g s).mp lines).2⟩

/-- Equality of the six labeled entries in rows 0 and 1 of the canonical
core forces equality of the original primitive square boards. -/
theorem board_eq_of_first_two_core_rows {g g' : Fin 3 → Fin 3 → ℤ} {s s' : ℤ}
    (lines : Lines g s) (prim : Primitive g) (inj : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (lines' : Lines g' s') (prim' : Primitive g') (inj' : g'.Injective2)
    (sq' : ∀ i j, PositiveSquare (g' i j))
    (same : ∀ j : Fin 3, residual (root g) 0 j=residual (root g') 0 j ∧
      residual (root g) 1 j=residual (root g') 1 j) :
    g=g' := by
  obtain ⟨e,a,b,rfl⟩ := centered_form lines sq
  obtain ⟨f,a',b',rfl⟩ := centered_form lines' sq'
  obtain ⟨A,B⟩ := normalized_offsets_eq_of_first_two_core_rows prim inj sq prim' inj' sq' same
  obtain ⟨rfl,rfl,rfl⟩ := primitive_normalized_injective (center_pos sq) (center_pos sq') prim prim' A B
  rfl

#print axioms normalized_offsets_eq_of_first_two_core_rows
#print axioms board_eq_of_first_two_core_rows

end MagicSquareCenter.CubeCore
