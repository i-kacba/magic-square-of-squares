import MagicSquareResearch.HeavyCornerElevenHalving
import MagicSquareResearch.SquarefreeDoublePairGeometry

/-! The two doubled corners are excluded by elementary height descent on X₁(11). -/
namespace HeavyCornerEleven

private theorem height_nonneg (x : ℚ) : 0 ≤ height x :=
  (abs_nonneg _).trans (le_max_left ..)

theorem abscissa {x z : ℚ} (h : z^2=4*x^3-4*x^2+1) : x=0 ∨ x=1 := by
  suffices claim : ∀ n : ℕ, ∀ {x z : ℚ}, z^2=4*x^3-4*x^2+1 →
      (height x).toNat = n → x=0 ∨ x=1 by
    exact claim _ h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x z h hn
    by_cases small : height x ≤ 3
    · exact small_point h small
    obtain ⟨u,v,H,D⟩ := half_abscissa h
    have growth := height_le_dup u
    rw [D] at growth
    have lower : height u < height x := by
      by_contra! contra
      have a4 : 4 ≤ height x := by omega
      have a3 : 64 ≤ (height x)^3 := by
        simpa using pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 4) a4 3
      have a0 := height_nonneg x
      have pow := pow_le_pow_left₀ a0 contra 4
      nlinarith only [pow,growth,mul_le_mul_of_nonneg_right a3 a0,a4]
    have smaller : (height u).toNat < n := by
      rw [← hn]
      have := height_nonneg u
      omega
    rcases ih _ smaller H rfl with U | U
    · rw [U] at D
      have E : dup 0 = 1 := by norm_num [dup_eq_formula,dupNum,dupDen]
      exact Or.inr (D.symm.trans E)
    · rw [U] at D
      have E : dup 1 = 0 := by norm_num [dup_eq_formula,dupNum,dupDen]
      exact Or.inl (D.symm.trans E)

theorem eleven_abscissa {x y : ℚ} (h : y^2+y=x^3-x^2) : x=0 ∨ x=1 :=
  abscissa (x:=x) (z:=2*y+1) (by linear_combination 4*h)

theorem no_corner_pair {r t z : ℚ} (rn : r≠0) (tn : t≠0) (unit : r^2+t^2=1)
    (square : z^2=1-4*r^2*(1-r^2)^2) : False := by
  have E : 1-r^2=t^2 := by linarith only [unit]
  rw [E] at square
  have h : z^2=4*(t^2)^3-4*(t^2)^2+1 := by
    linear_combination square-4*t^4*unit
  rcases abscissa h with H | H
  · nlinarith only [H,sq_pos_of_ne_zero tn]
  · nlinarith only [H,unit,sq_pos_of_ne_zero rn]

theorem no_doubled_corners {a b : ℚ} (an : a≠0) (bn : b≠0)
    (P : MagicSquareCenter.SquarefreeDoublePair.PairData a b (a+b) (a-b)) : False := by
  obtain ⟨z,h⟩ := (isSquare_iff_exists_sq _).mp
    (MagicSquareCenter.SquarefreeDoublePair.corners_square an bn P)
  exact no_corner_pair P.rne P.tne P.circle h.symm

#print axioms eleven_abscissa
#print axioms no_corner_pair
#print axioms no_doubled_corners
end HeavyCornerEleven

