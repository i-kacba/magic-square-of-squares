import MagicSquareResearch.CubeCoreBoard
import MagicSquareResearch.ResidueBranches

/-! Congruences for the signed minors of the canonical cube core. -/

namespace MagicSquareCenter.CubeCore

/-- The determinant of the indicated rectangle of squared roots, over the integers. -/
def signedSquareMinor (h : Fin 3 → Fin 3 → ℕ) (i i' j j' : Fin 3) : ℤ :=
  (h i j:ℤ)^2*(h i' j':ℤ)^2-(h i j':ℤ)^2*(h i' j:ℤ)^2

private theorem unit_square_mod24 :
    ∀ c : Fin 24, c.val%2=1 → c.val%3≠0 → (c.val:ZMod 24)^2=1 := by decide

private theorem pair_square_mod24 :
    ∀ x y : ZMod 24, x^2+y^2=2 → x^2=1 := by decide

private theorem center_square_mod24 {e : ℕ} {a b : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    (e:ZMod 24)^2=1 := by
  have odd := Nat.odd_iff.mp (primitive_center_odd prim sq)
  have no3 : e%3≠0 := by
    intro z
    have H := primitive_center_prime_mod_four Nat.prime_three
      (Nat.dvd_iff_mod_eq_zero.mpr z) prim sq
    omega
  let c : Fin 24 := ⟨e%24,Nat.mod_lt _ (by decide)⟩
  have c2 : c.val%2=1 := by
    change e%24%2=1
    rwa [Nat.mod_mod_of_dvd _ (by decide : 2∣24)]
  have c3 : c.val%3≠0 := by
    change e%24%3≠0
    rwa [Nat.mod_mod_of_dvd _ (by decide : 3∣24)]
  have cub := unit_square_mod24 c c2 c3
  change ((e%24:ℕ):ZMod 24)^2=1 at cub
  rwa [ZMod.natCast_mod] at cub

/-- Every horizontal step in the arithmetic arrangement is a multiple of 24. -/
theorem horizontal_step_dvd_24 {e : ℕ} {a b : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) : (24:ℤ) ∣ b := by
  obtain ⟨_,x,hx⟩ := sq 0 2
  obtain ⟨_,y,hy⟩ := sq 2 0
  change (e:ℤ)^2+b=(x:ℤ)^2 at hx
  change (e:ℤ)^2-b=(y:ℤ)^2 at hy
  have pair : (x:ℤ)^2+(y:ℤ)^2=2*(e:ℤ)^2 := by linarith
  have P : (x:ZMod 24)^2+(y:ZMod 24)^2=2*(e:ZMod 24)^2 := by
    exact_mod_cast congrArg (Int.castRingHom (ZMod 24)) pair
  have ec := center_square_mod24 prim sq
  rw [ec,mul_one] at P
  have X : (e:ZMod 24)^2+(b:ZMod 24)=(x:ZMod 24)^2 := by
    exact_mod_cast congrArg (Int.castRingHom (ZMod 24)) hx
  rw [ec,pair_square_mod24 _ _ P] at X
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd b 24).mp (by linear_combination X)

private theorem coprime_576_of_square_mod24 {x : ℕ} (sq24 : (x:ZMod 24)^2=1) :
    x.Coprime 576 := by
  have hd : (24:ℤ)∣(x:ℤ)^2-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 24).mp (by
    simp only [Int.cast_sub,Int.cast_pow,Int.cast_natCast,Int.cast_one,sq24,sub_self])
  obtain ⟨k,hk⟩ := hd
  have cop : IsCoprime (x:ℤ) (24:ℤ) :=
    ⟨(x:ℤ),-k,by linear_combination hk⟩
  apply Nat.isCoprime_iff_coprime.mp
  change IsCoprime (x:ℤ) ((24:ℤ)^2)
  exact cop.pow_right

private theorem core_congruence_centered {e : ℕ} {a b : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (inj : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    let h := root (grid ((e:ℤ)^2) a b)
    (∀ i i' j j', (576:ℤ)∣signedSquareMinor (residual h) i i' j j') ∧
      (∀ i, (row h i).Coprime 576) ∧ (∀ j, (col h j).Coprime 576) := by
  intro h
  have cell (i j : Fin 3) : (h i j:ℤ)^2=(e:ℤ)^2+axis i*a+axis j*b :=
    (root_sq sq i j).trans (value_grid _ _ _ i j)
  have e24 := center_square_mod24 prim sq
  let opp : Fin 3 → Fin 3 := ![2,1,0]
  have axis_opp (i : Fin 3) : axis (opp i) = -axis i := by fin_cases i <;> decide
  have sq24 (i j : Fin 3) : (h i j:ZMod 24)^2=1 := by
    have H : (h i j:ℤ)^2+(h (opp i) (opp j):ℤ)^2=2*(e:ℤ)^2 := by
      rw [cell,cell,axis_opp,axis_opp]
      ring
    have P := congrArg (Int.castRingHom (ZMod 24)) H
    change (((h i j:ℤ)^2+(h (opp i) (opp j):ℤ)^2:ℤ):ZMod 24)=
      ((2*(e:ℤ)^2:ℤ):ZMod 24) at P
    push_cast at P
    rw [e24,mul_one] at P
    exact pair_square_mod24 _ _ P
  have cell24 (i j : Fin 3) :
      1=(e:ZMod 24)^2+(axis i:ZMod 24)*(a:ZMod 24)+(axis j:ZMod 24)*(b:ZMod 24) := by
    have P := congrArg (fun z : ℤ => (z:ZMod 24)) (cell i j)
    push_cast at P
    rwa [sq24] at P
  have axis_two : axis (2:Fin 3)=1 := by decide
  have axis_one : axis (1:Fin 3)=0 := by decide
  have a24 : (24:ℤ)∣a := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd a 24).mp
    have H := cell24 2 1
    simp only [axis_two,axis_one,e24,Int.cast_one,Int.cast_zero,one_mul,zero_mul,add_zero] at H
    linear_combination -H
  have b24 := horizontal_step_dvd_24 prim sq
  have row_co (i : Fin 3) : (row h i).Coprime 576 :=
    (coprime_576_of_square_mod24 (sq24 i 0)).of_dvd_left (content_dvd _ 0)
  have col_co (j : Fin 3) : (col h j).Coprime 576 :=
    (coprime_576_of_square_mod24 (sq24 0 j)).of_dvd_left (content_dvd _ 0)
  obtain ⟨fac,_,_⟩ := board_data prim inj sq
  have factor (r s : Fin 3) : h r s = row h r*col h s*residual h r s := fac r s
  refine ⟨?_,row_co,col_co⟩
  intro i i' j j'
  have raw : (576:ℤ)∣signedSquareMinor h i i' j j' := by
    have E : signedSquareMinor h i i' j j' = a*b*((axis i-axis i')*(axis j'-axis j)) := by
      unfold signedSquareMinor
      rw [cell,cell,cell,cell]
      ring
    rw [E]
    change (24:ℤ)*24 ∣ _
    exact dvd_mul_of_dvd_left (mul_dvd_mul a24 b24) _
  have E : signedSquareMinor h i i' j j' =
      (row h i:ℤ)^2*(row h i':ℤ)^2*(col h j:ℤ)^2*(col h j':ℤ)^2 *
        signedSquareMinor (residual h) i i' j j' := by
    unfold signedSquareMinor
    simp only [factor,Nat.cast_mul,mul_pow]
    ring
  have rd (r : Fin 3) : IsCoprime (576:ℤ) ((row h r:ℤ)^2) :=
    (Nat.isCoprime_iff_coprime.mpr (row_co r).symm).pow_right
  have cd (s : Fin 3) : IsCoprime (576:ℤ) ((col h s:ℤ)^2) :=
    (Nat.isCoprime_iff_coprime.mpr (col_co s).symm).pow_right
  exact ((((rd i).mul_right (rd i')).mul_right (cd j)).mul_right (cd j')).dvd_of_dvd_mul_left
    (E ▸ raw)

/-- On the canonical core of a primitive board, every signed square
minor is divisible by 576 and all line contents are coprime to 576. -/
theorem board_core_congruence {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (prim : Primitive g) (inj : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j)) :
    let h := root g
    (∀ i i' j j', (576:ℤ)∣signedSquareMinor (residual h) i i' j j') ∧
      (∀ i, (row h i).Coprime 576) ∧ (∀ j, (col h j).Coprime 576) := by
  obtain ⟨e,he⟩ := (sq 1 1).2
  have normal := ((lines_iff g s).mp lines).2
  rw [he] at normal
  exact normal.symm ▸ core_congruence_centered (normal ▸ prim) (normal ▸ inj) (normal ▸ sq)

/-- The signed northwest square minor and its two cofactor weights. -/
theorem board_nw_minor_dvd_576 {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (prim : Primitive g) (inj : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j)) :
    let h := root g
    let c := residual h
    ((576:ℤ)∣(c 0 0:ℤ)^2*(c 1 1:ℤ)^2-(c 0 1:ℤ)^2*(c 1 0:ℤ)^2) ∧
      (row h 2).Coprime 576 ∧ (col h 2).Coprime 576 := by
  obtain ⟨minor,rows,cols⟩ := board_core_congruence lines prim inj sq
  exact ⟨minor 0 1 0 1,rows 2,cols 2⟩

#print axioms board_core_congruence
#print axioms board_nw_minor_dvd_576

end MagicSquareCenter.CubeCore
