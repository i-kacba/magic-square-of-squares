import MagicSquareResearch.CubeCoreTwoRowColumnBound

/-! An effective bound for the whole board from six bounded residual roots. -/
namespace MagicSquareCenter.CubeCore

private theorem adjacent_rows_coprime {g : Fin 3 → Fin 3 → ℤ}
    (prim : Primitive g) (sq : ∀ i j, PositiveSquare (g i j))
    (means : ∀ j, (root g 0 j)^2+(root g 2 j)^2=2*(root g 1 j)^2) :
    (row (root g) 0).Coprime (row (root g) 1) := by
  apply Nat.coprime_of_dvd'
  intro p pp p0 p1
  exfalso
  apply prim p pp
  have two {i : Fin 3} (pd : p ∣ row (root g) i) (j : Fin 3) : (p:ℤ) ∣ (root g i j:ℤ)^2 :=
    dvd_pow (by exact_mod_cast pd.trans (content_dvd _ j)) (by decide)
  intro i j
  obtain ⟨r,t,pos⟩ := position_surjective i j
  have at_cell : (p:ℤ) ∣ (root g r t:ℤ)^2 := by
    fin_cases r
    · exact two p0 t
    · exact two p1 t
    · have eq : (root g 2 t:ℤ)^2=2*(root g 1 t:ℤ)^2-(root g 0 t:ℤ)^2 := by
        have m : (root g 0 t:ℤ)^2+(root g 2 t:ℤ)^2=2*(root g 1 t:ℤ)^2 := by
          exact_mod_cast means t
        linarith
      change (p:ℤ) ∣ (root g 2 t:ℤ)^2
      rw [eq]
      exact dvd_sub (dvd_mul_of_dvd_right (two p1 t) _) (two p0 t)
  simpa only [root_sq sq,value,pos] using at_cell

private theorem center_bound {e P : ℕ} {a b : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (cap : ∀ i j, i ≠ 2 → col (root (grid ((e:ℤ)^2) a b)) j *
      residual (root (grid ((e:ℤ)^2) a b)) i j ≤ P) :
    48*e^2 < P^4 := by
  let g := grid ((e:ℤ)^2) a b
  let h := root g
  let d := row h
  let U (i j : Fin 3) := col h j * residual h i j
  obtain ⟨fac,dp,_,_,_,_,_,means,_,_⟩ := board_data prim inj sq
  have H (i j : Fin 3) : h i j = d i*U i j := (fac i j).trans (Nat.mul_assoc ..)
  have cell (i j : Fin 3) : (h i j:ℤ)^2=(e:ℤ)^2+axis i*a+axis j*b :=
    (root_sq sq i j).trans (value_grid _ _ _ i j)
  let step (i : Fin 3) : ℤ := (U i 1:ℤ)^2-(U i 0:ℤ)^2
  have step_eq (i : Fin 3) : (d i:ℤ)^2 * step i = b := by
    have A := cell i 1
    have B := cell i 0
    simp only [H,Nat.cast_mul,mul_pow] at A B
    simp [axis] at A B
    dsimp [step]
    linear_combination A-B
  have gap : b≠0 := by
    intro z
    have k := inj (show grid ((e:ℤ)^2) a b 0 2 = grid ((e:ℤ)^2) a b 1 1 by simp [grid,z])
    exact (by decide : (0:Fin 3)≠1) k.1
  have cop := adjacent_rows_coprime prim sq means
  have axes : IsCoprime ((d 1:ℤ)^2) ((d 0:ℤ)^2) :=
    (Nat.isCoprime_iff_coprime.mpr cop.symm).pow
  have d1 : (d 1:ℤ)^2 ∣ step 0 := axes.dvd_of_dvd_mul_left
    (by rw [step_eq 0]; exact ⟨_,(step_eq 1).symm⟩)
  have d24 (i : Fin 3) : IsCoprime (24:ℤ) ((d i:ℤ)^2) := by
    have co := (board_core_congruence (grid_lines _ _ _) prim inj sq).2.1 i
    exact (Nat.isCoprime_iff_coprime.mpr (co.of_dvd_right (by decide : 24∣576)).symm).pow_right
  have div24 : (24:ℤ) ∣ step 0 := (d24 0).dvd_of_dvd_mul_left
    (by rw [step_eq 0]; exact horizontal_step_dvd_24 prim sq)
  have div := (d24 1).mul_dvd div24 d1
  have nz : step 0 ≠ 0 := by intro z; exact gap (by rw [←step_eq 0,z,mul_zero])
  have lower : (24:ℤ)*(d 1:ℤ)^2 ≤ |step 0| :=
    Int.le_of_dvd (abs_pos.mpr nz) (div.trans (self_dvd_abs _))
  have diff : 2*step 0=(U 0 2:ℤ)^2-(U 0 0:ℤ)^2 := by
    have A := cell 0 0
    have B := cell 0 1
    have C := cell 0 2
    simp only [H,Nat.cast_mul,mul_pow] at A B C
    simp [axis] at A B C
    have dn : (d 0:ℤ)^2 ≠ 0 := by have hp : 0<d 0 := dp 0; positivity
    apply mul_left_cancel₀ dn
    dsimp [step]
    linear_combination 2*B-A-C
  have small (i j : Fin 3) (ij : i≠2) : (U i j:ℤ)^2 ≤ (P:ℤ)^2 := by
    exact_mod_cast Nat.pow_le_pow_left (cap i j ij) 2
  have positive (j : Fin 3) : 0 < (U 0 j:ℤ)^2 := by
    have q := (sq (position 0 j).1 (position 0 j).2).1
    change 0<value g 0 j at q
    rw [←root_sq sq] at q
    change 0 < (h 0 j:ℤ)^2 at q
    rw [H] at q
    have un : U 0 j≠0 := by intro z; simp [z] at q
    positivity
  have hi : |(U 0 2:ℤ)^2-(U 0 0:ℤ)^2| < (P:ℤ)^2 :=
    abs_lt.mpr ⟨by linarith [small 0 0 (by decide),positive 2],
                by linarith [small 0 2 (by decide),positive 0]⟩
  rw [←diff,abs_mul,abs_of_nonneg (by decide : (0:ℤ)≤2)] at hi
  have line : 48*(d 1:ℤ)^2 < (P:ℤ)^2 := by linarith
  have ec : (e:ℤ)^2=(d 1:ℤ)^2*(U 1 1:ℤ)^2 := by
    have K := cell 1 1
    simpa [axis,H,mul_pow] using K.symm
  have pp : 0 < (P:ℤ)^2 := by linarith [positive 0,small 0 0 (by decide)]
  have scale := mul_lt_mul_of_pos_right line pp
  have sb := mul_le_mul_of_nonneg_left (small 1 1 (by decide)) (by positivity : 0 ≤ 48*(d 1:ℤ)^2)
  exact_mod_cast (show 48*(e:ℤ)^2 < (P:ℤ)^4 by rw [ec]; linarith only [sb,scale,show (P:ℤ)^2*(P:ℤ)^2=(P:ℤ)^4 by ring])

/-- Six residual entries in two adjacent rows bound the center and every original cell. -/
theorem board_height_of_two_core_rows {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e B : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (prim : Primitive g) (inj : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j))
    (cap : ∀ i j, i≠2 → residual (root g) i j ≤ B) :
    48*e^2 < (B^3/24)^4 ∧ ∀ i j, 24*(g i j) < ((B^3/24:ℕ):ℤ)^4 := by
  have normal := ((lines_iff g s).mp lines).2
  rw [center] at normal
  have cols := (board_two_row_column_bounds lines prim inj sq cap).2.2.1
  have small (i j : Fin 3) (k : i≠2) : col (root g) j * residual (root g) i j ≤ B^3/24 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<24)).mpr
    simpa [Nat.mul_comm] using cols i j k
  have height := center_bound (normal ▸ prim) (normal ▸ inj) (normal ▸ sq) (normal ▸ small)
  refine ⟨height,?_⟩
  let rev : Fin 3 → Fin 3 := ![2,1,0]
  have axis_rev (i : Fin 3) : axis (rev i) = -axis i := by fin_cases i <;> decide
  intro i j
  obtain ⟨r,t,pos⟩ := position_surjective i j
  have sum : value g r t + value g (rev r) (rev t) = 2*(e:ℤ)^2 := by
    rw [normal,value_grid,value_grid,axis_rev,axis_rev]
    ring
  have hp := (sq (position (rev r) (rev t)).1 (position (rev r) (rev t)).2).1
  change 0<value g (rev r) (rev t) at hp
  have eq : value g r t = g i j := by simp only [value,pos]
  rw [eq] at sum
  have cast : 48*(e:ℤ)^2 < ((B^3/24:ℕ):ℤ)^4 := by exact_mod_cast height
  linarith

#print axioms board_height_of_two_core_rows
end MagicSquareCenter.CubeCore
