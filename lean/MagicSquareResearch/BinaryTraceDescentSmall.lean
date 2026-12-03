import MagicSquareResearch.BinaryTraceDescentLocal
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.NormNum.NatSqrt

/-! The finite base of the duplication height descent. -/
namespace BinaryTraceDescent

private def smallCheck (i : Fin 11) (j : Fin 5) : Prop :=
  let a := (i.val:ℤ)-5
  let b := (j.val:ℤ)+1
  let n := weightedCubic (1:ℤ) a b * b
  ((Int.sqrt n)^2 = n → a=0) ∧ (Int.sqrt (-5*n))^2 ≠ -5*n

private instance (i : Fin 11) (j : Fin 5) : Decidable (smallCheck i j) := by
  unfold smallCheck
  infer_instance

set_option maxHeartbeats 600000 in
private theorem small_table (i : Fin 11) (j : Fin 5) : smallCheck i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [smallCheck,weightedCubic,Int.sqrt,Int.toNat_of_nonpos]
  all_goals
    conv in (Int.toNat _) => whnf
    norm_num

private theorem check_square {d a b : ℤ} (hd : d=1 ∨ d= -5)
    (la : -5 ≤ a) (ra : a ≤ 5) (lb : 1 ≤ b) (rb : b ≤ 5)
    (H : IsSquare (d * weightedCubic (1:ℤ) a b * b)) : a = 0 := by
  let i : Fin 11 := ⟨(a+5).toNat, by omega⟩
  let j : Fin 5 := ⟨(b-1).toNat, by omega⟩
  have I : (i.val:ℤ)-5 = a := by dsimp [i]; omega
  have J : (j.val:ℤ)+1 = b := by dsimp [j]; omega
  have T := small_table i j
  dsimp only [smallCheck] at T
  rw [I,J] at T
  obtain ⟨r,Hr⟩ := H
  have S := (Int.exists_mul_self _).mp ⟨r,Hr.symm⟩
  rcases hd with rfl | rfl
  · apply T.1
    simpa [pow_two] using S
  · exfalso
    apply T.2
    simpa [pow_two,mul_assoc] using S

/-- On either twist, a rational point with reduced normalized numerator
and denominator bounded by five has abscissa zero. -/
theorem small_abscissa {d : ℤ} (hd : d=1 ∨ d= -5) {x y : ℚ}
    (h : y^2=x^3+(d:ℚ)*(x+d)^2)
    (hn : |(x/(d:ℚ)).num| ≤ 5) (hb : (x/(d:ℚ)).den ≤ 5) : x = 0 := by
  let t := x/(d:ℚ)
  let a := t.num
  let b := (t.den:ℤ)
  have D0 : (d:ℚ) ≠ 0 := by rcases hd with rfl | rfl <;> norm_num
  have B0 : (b:ℚ) ≠ 0 := by dsimp [b]; exact_mod_cast t.den_ne_zero
  have X : x = (d:ℚ)*t := by
    dsimp [t]
    rw [mul_comm,div_mul_cancel₀ _ D0]
  have E : (y/(d:ℚ))^2 = (d:ℚ)*(t^3+(t+1)^2) := by
    rw [div_pow,h,X,twist_identity]
    field_simp
  have ER : ((y/(d:ℚ))*(b:ℚ)^2)^2 =
      ((d*weightedCubic (1:ℤ) a b*b:ℤ):ℚ) := by
    rw [mul_pow,E,← Rat.num_div_den t]
    push_cast [weightedCubic]
    simp only [a,b,Int.cast_natCast,one_mul] at B0 ⊢
    field_simp
  have sq : IsSquare ((d*weightedCubic (1:ℤ) a b*b:ℤ):ℚ) := by
    exact (isSquare_iff_exists_sq _).mpr ⟨_,ER.symm⟩
  have sq' : IsSquare (d*weightedCubic (1:ℤ) a b*b) := by
    have S := (Rat.isSquare_iff.mp sq).1
    rwa [Rat.num_intCast] at S
  have Bpos : 1 ≤ b := by dsimp [b]; exact_mod_cast t.den_pos
  have Bup : b ≤ 5 := by dsimp [b,t]; exact_mod_cast hb
  have a0 := check_square hd (abs_le.mp hn).1 (abs_le.mp hn).2 Bpos Bup sq'
  have tz : t=0 := Rat.num_eq_zero.mp a0
  rw [X,tz,mul_zero]

#print axioms small_abscissa
end BinaryTraceDescent

