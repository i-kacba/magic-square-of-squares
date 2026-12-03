import MagicSquareResearch.NoncongruentAxisFermat
import MagicSquareResearch.CircleAxis

/-! A nonzero square corner pair rules out equality in the two-triangle Cauchy bound. -/
namespace MagicSquareNoncongruentAxis
open MagicSquareCenter MagicSquareCircleHeight MagicSquareCircleAxis

/-- Proportionality of the corresponding legs in absolute value would make
one normalized corner offset a signed nonzero square, contradicting Fermat. -/
theorem abs_cross_ne_of_corner_pair (T S : Triangle) {e : ℕ} (he : e^2 = T.h*S.h)
    (ha : T.a*S.a ≠ 0) (sa : Pair ((e:ℤ)^2) (T.a*S.a)) :
    |T.a| * |S.b| ≠ |T.b| * |S.a| := by
  intro hab
  have cross : T.a^2*S.b^2 = T.b^2*S.a^2 := by
    have sqeq := congrArg (fun z : ℤ => z^2) hab
    change (|T.a| * |S.b|)^2 = (|T.b| * |S.a|)^2 at sqeq
    simpa only [mul_pow,sq_abs] using sqeq
  have t := T.circle
  have s := S.circle
  have match_sq : T.a^2*(S.h:ℤ)^2 = S.a^2*(T.h:ℤ)^2 := by
    linear_combination cross - T.a^2*s + S.a^2*t
  have hT : (T.h:ℚ) ≠ 0 := by exact_mod_cast T.pos.ne'
  have hS : (S.h:ℚ) ≠ 0 := by exact_mod_cast S.pos.ne'
  have eq : (e:ℚ)^2 = (T.h:ℚ)*S.h := by exact_mod_cast he
  have heq : (e:ℚ)^2 ≠ 0 := by rw [eq]; exact mul_ne_zero hT hS
  let x : ℚ := (T.a:ℚ)/T.h
  let y : ℚ := (S.a:ℚ)/S.h
  have hxy : y^2 = x^2 := by
    dsimp [x,y]
    rw [div_pow, div_pow]
    apply (div_eq_div_iff (pow_ne_zero _ hS) (pow_ne_zero _ hT)).mpr
    exact_mod_cast match_sq.symm
  have hx : x ≠ 0 := div_ne_zero (by exact_mod_cast (mul_ne_zero_iff.mp ha).1) hT
  have hprod : x*y = ((T.a*S.a:ℤ):ℚ)/(e:ℚ)^2 := by
    dsimp [x,y]
    rw [eq, div_mul_div_comm, Int.cast_mul]
  have corners : Pair (1:ℚ) (x*y) := by
    have esq : IsSquare ((e:ℚ)^2) := (isSquare_iff_exists_sq _).mpr ⟨e,rfl⟩
    have plus := (Rat.isSquare_intCast_iff.mpr sa.1).div esq
    have minus := (Rat.isSquare_intCast_iff.mpr sa.2).div esq
    push_cast at plus minus
    rw [hprod]
    exact ⟨by simpa only [add_div,div_self heq,Int.cast_mul] using plus,
      by simpa only [sub_div,div_self heq,Int.cast_mul] using minus⟩
  have center : IsSquare (1:ℚ) := by simp
  rcases eq_or_eq_neg_of_sq_eq_sq y x hxy with hy | hy
  · rw [hy, ← pow_two] at corners
    exact no_square_progression hx center corners.2 corners.1
  · rw [hy, mul_neg, ← pow_two] at corners
    exact no_square_progression hx center
      (by simpa only [← sub_eq_add_neg] using corners.1)
      (by simpa only [sub_neg_eq_add] using corners.2)

/-- The square product of the hypotenuses and one nonzero square corner pair
force strict positivity of every entry of the centered grid. -/
theorem grid_pos_of_corner_pair (T S : Triangle) {e : ℕ} (he : e^2 = T.h*S.h)
    (ha : T.a*S.a ≠ 0) (sa : Pair ((e:ℤ)^2) (T.a*S.a)) :
    ∀ i j, 0 < grid ((e:ℤ)^2) (T.a*S.a) (T.b*S.b) i j := by
  let a := T.a*S.a
  let b := T.b*S.b
  have eq : (e:ℤ)^2 = (T.h:ℤ)*S.h := by exact_mod_cast he
  have det := abs_cross_ne_of_corner_pair T S he ha sa
  have cauchy :
      ((e:ℤ)^2)^2 - (|a| + |b|)^2 = (|T.a| * |S.b| - |T.b| * |S.a|)^2 := by
    have t := T.circle
    have s := S.circle
    rw [← sq_abs T.a, ← sq_abs T.b] at t
    rw [← sq_abs S.a, ← sq_abs S.b] at s
    rw [eq]
    dsimp [a,b]
    rw [abs_mul, abs_mul]
    linear_combination -(S.h:ℤ)^2*t - (|T.a| ^2+|T.b| ^2)*s
  have bound : |a| + |b| < (e:ℤ)^2 := by
    apply (sq_lt_sq₀ (by positivity) (sq_nonneg _)).mp
    linarith only [cauchy, sq_pos_of_ne_zero (sub_ne_zero.mpr det)]
  change ∀ i j, 0 < grid ((e:ℤ)^2) a b i j
  intro i j
  fin_cases i <;> fin_cases j <;> simp [grid] <;>
    linarith only [bound, le_abs_self a, neg_abs_le a, abs_nonneg a,
      le_abs_self b, neg_abs_le b, abs_nonneg b]

#print axioms abs_cross_ne_of_corner_pair
#print axioms grid_pos_of_corner_pair

end MagicSquareNoncongruentAxis
