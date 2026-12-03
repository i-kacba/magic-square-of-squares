import MagicSquareResearch.WitnessCoreCrossRatio

/-! A paired local obstruction on the Bremner cross-ratio fibre. -/
namespace MagicSquareCenter.Witness.CoreCrossRatioBremner

open MagicSquareCenter.CubeCore
open MagicSquareCenter.Witness.CoreCrossRatio (Cross)

private theorem arithmetic_square {e : ℕ} {a b : ℤ}
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) (i j : Fin 3) :
    0 < (e:ℤ)^2+axis i*a+axis j*b ∧ IsSquare ((e:ℤ)^2+axis i*a+axis j*b) := by
  have h := sq (position i j).1 (position i j).2
  change PositiveSquare (value (grid ((e:ℤ)^2) a b) i j) at h
  rw [value_grid] at h
  obtain ⟨pos,r,hr⟩ := h
  exact ⟨pos,(isSquare_iff_exists_sq _).mpr ⟨r,hr⟩⟩

private theorem quotient_square {z k l : ℤ} (ks : IsSquare k) (ls : IsSquare l)
    (k0 : k≠0) (h : z*k=l) : IsSquare z := by
  have H : (z:ℚ)*(k:ℚ)=(l:ℚ) := by exact_mod_cast h
  have K : (k:ℚ)≠0 := by exact_mod_cast k0
  apply Rat.isSquare_intCast_iff.mp
  rw [(eq_div_iff K).mpr H]
  exact (Rat.isSquare_intCast_iff.mpr ls).div (Rat.isSquare_intCast_iff.mpr ks)

theorem companion_integer_squares {e u v : ℕ} {a b : ℤ}
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (cross : Cross e a b u v) :
    let m : ℤ := (e:ℤ)^2
    IsSquare (2*(v:ℤ)^2*m-(u:ℤ)^2*(m-a)) ∧
    IsSquare (2*(v:ℤ)^2*m-(u:ℤ)^2*(m-b)) := by
  let m : ℤ := (e:ℤ)^2
  have hb : 0 < m-b ∧ IsSquare (m-b) := by
    simpa [m,axis,sub_eq_add_neg] using arithmetic_square sq 1 0
  have ha : 0 < m-a ∧ IsSquare (m-a) := by
    simpa [m,axis,sub_eq_add_neg] using arithmetic_square sq 0 1
  have hc : IsSquare (m+a-b) := by
    simpa [m,axis,sub_eq_add_neg] using (arithmetic_square sq 2 0).2
  have hd : IsSquare (m-a+b) := by
    simpa [m,axis,sub_eq_add_neg] using (arithmetic_square sq 0 2).2
  have V : IsSquare ((v:ℤ)^2*m) := by
    exact (isSquare_iff_exists_sq _).mpr ⟨(v:ℤ)*e,by dsimp [m]; ring⟩
  have H : (u:ℤ)^2*(m-a)*(m-b)=(v:ℤ)^2*m*(m-a-b) := cross
  refine ⟨quotient_square hb.2 (V.mul hc) (ne_of_gt hb.1) ?_,
          quotient_square ha.2 (V.mul hd) (ne_of_gt ha.1) ?_⟩
  · linear_combination -H
  · linear_combination -H

private def sq47 (x : ZMod 47) : Prop :=
  x.val ∈ ([0,1,2,3,4,6,7,8,9,12,14,16,17,18,21,24,25,27,28,32,34,36,37,42]:List ℕ)

private theorem square_in_table : ∀ r : ZMod 47, sq47 (r^2) := by
  unfold sq47
  decide +kernel

set_option maxHeartbeats 800000 in
private theorem native_table :
    ∀ x y : ZMod 47,
      (∀ i j : Fin 3, sq47 (1+(axis i:ZMod 47)*x+(axis j:ZMod 47)*y)) →
      3*(1-x)*(1-y)=1-x-y → x=0 ∨ y=0 := by
  unfold sq47
  decide +kernel

private theorem neg_square_table :
    ∀ z k : ZMod 47, k≠0 → z^2≠ -(k^2) := by
  decide +kernel

private theorem axis_obstruction {e u v : ℕ} {a : ℤ}
    (ee : (e:ZMod 47)≠0) (v0 : (v:ZMod 47)≠0)
    (uv : (u:ZMod 47)^2=3*(v:ZMod 47)^2)
    (a0 : (a:ZMod 47)=0)
    (h : IsSquare (2*(v:ℤ)^2*(e:ℤ)^2-(u:ℤ)^2*((e:ℤ)^2-a))) : False := by
  let _ : Fact (Nat.Prime 47) := ⟨by decide⟩
  obtain ⟨z,hz⟩ := h.exists_sq
  have E : 2*(v:ZMod 47)^2*(e:ZMod 47)^2-(u:ZMod 47)^2*((e:ZMod 47)^2-(a:ZMod 47)) =
      (z:ZMod 47)^2 := by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_ofNat] using
      congrArg (fun w : ℤ => (w:ZMod 47)) hz
  rw [uv,a0,sub_zero] at E
  have neg : (z:ZMod 47)^2= -(((v:ZMod 47)*(e:ZMod 47))^2) := by
    linear_combination -E
  exact neg_square_table z ((v:ZMod 47)*(e:ZMod 47)) (mul_ne_zero v0 ee) neg

/-- All reduced markers whose square is three modulo 47 are excluded. -/
theorem no_fibre_mod47 {e u v : ℕ} {a b : ℤ}
    (v0 : (v:ZMod 47)≠0) (uv : (u:ZMod 47)^2=3*(v:ZMod 47)^2)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (cross : Cross e a b u v) : False := by
  let _ : Fact (Nat.Prime 47) := ⟨by decide⟩
  let M : ZMod 47 := (e:ZMod 47)^2
  have ee : (e:ZMod 47)≠0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff e 47).mp z
    have I := primitive_center_prime_mod_four (by decide : Nat.Prime 47) d prim sq
    norm_num at I
  have m0 : M≠0 := pow_ne_zero 2 ee
  let x : ZMod 47 := (a:ZMod 47)/M
  let y : ZMod 47 := (b:ZMod 47)/M
  have xk : x*M=(a:ZMod 47) := div_mul_cancel₀ _ m0
  have yk : y*M=(b:ZMod 47) := div_mul_cancel₀ _ m0
  have S (i j : Fin 3) : sq47 (1+(axis i:ZMod 47)*x+(axis j:ZMod 47)*y) := by
    obtain ⟨_,sr⟩ := arithmetic_square sq i j
    obtain ⟨r,hr⟩ := sr.exists_sq
    have E : M+(axis i:ZMod 47)*(a:ZMod 47)+(axis j:ZMod 47)*(b:ZMod 47)=(r:ZMod 47)^2 := by
      simpa only [M,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_natCast] using
        congrArg (fun w : ℤ => (w:ZMod 47)) hr
    have H : 1+(axis i:ZMod 47)*x+(axis j:ZMod 47)*y = ((r:ZMod 47)/(e:ZMod 47))^2 := by
      rw [div_pow,eq_div_iff (pow_ne_zero 2 ee),← E]
      change _*M=M+(axis i:ZMod 47)*(a:ZMod 47)+(axis j:ZMod 47)*(b:ZMod 47)
      linear_combination (axis i:ZMod 47)*xk+(axis j:ZMod 47)*yk
    rw [H]
    exact square_in_table _
  have E : (u:ZMod 47)^2*(M-(a:ZMod 47))*(M-(b:ZMod 47)) =
      (v:ZMod 47)^2*M*(M-(a:ZMod 47)-(b:ZMod 47)) := by
    unfold Cross at cross
    simpa only [M,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_natCast] using
      congrArg (fun w : ℤ => (w:ZMod 47)) cross
  have C : 3*(M-(a:ZMod 47))*(M-(b:ZMod 47)) = M*(M-(a:ZMod 47)-(b:ZMod 47)) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 v0)
    rw [uv] at E
    linear_combination E
  have CX : 3*(1-x)*(1-y)=1-x-y := by
    have E₁ : M*(1-x)=M-(a:ZMod 47) := by linear_combination -xk
    have E₂ : M*(1-y)=M-(b:ZMod 47) := by linear_combination -yk
    apply mul_right_cancel₀ (pow_ne_zero 2 m0)
    calc
      _ = 3*(M*(1-x))*(M*(1-y)) := by ring
      _ = M*(M-(a:ZMod 47)-(b:ZMod 47)) := by rw [E₁,E₂,C]
      _ = _ := by linear_combination M*xk+M*yk
  obtain ⟨ha,hb⟩ := companion_integer_squares sq cross
  rcases native_table x y S CX with hx|hy
  · exact axis_obstruction ee v0 uv (by simpa [hx] using xk.symm) ha
  · exact axis_obstruction ee v0 uv (by simpa [hy] using yk.symm) hb

theorem no_bremner_fibre {e : ℕ} {a b : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) :
    ¬ Cross e a b 1955 15293 := by
  intro h
  exact no_fibre_mod47 (by decide) (by decide) prim sq h

def controlGrid := grid 180625 41496 138600
def controlRoots₀ : Fin 3→ℕ := ![23,373,527]
def controlRoots₁ : Fin 3→ℕ := ![205,425,565]

theorem control_seven :
    (∀ j, (controlRoots₀ j:ℤ)^2=value controlGrid 0 j ∧
      (controlRoots₁ j:ℤ)^2=value controlGrid 1 j) ∧
    value controlGrid 2 0=(289:ℤ)^2 ∧
    (∀ j : Fin 3, j≠0 → let n := (value controlGrid 2 j).toNat
          0<n ∧ n.sqrt^2≠n) ∧ Lines controlGrid 541875 := by
  refine ⟨?_,?_,?_,grid_lines _ _ _⟩ <;> decide +kernel

theorem control_ratio :
    Cross 425 41496 138600 1955 15293 ∧ Nat.Coprime 1955 15293 ∧
    (23:ℕ)*425*15293=373*205*1955 ∧
    Nat.Prime 373 ∧ (373:ℕ)∣15293 ∧ (373:ℕ)%8=5 := by
  unfold Cross
  decide +kernel

#print axioms companion_integer_squares
#print axioms no_fibre_mod47
#print axioms no_bremner_fibre
#print axioms control_seven
#print axioms control_ratio

end MagicSquareCenter.Witness.CoreCrossRatioBremner
