import MagicSquareResearch.NoncongruentAxisFermat
import MagicSquareResearch.ThreePrimeBinaryComparison

/-! A rational square cannot be the average of distinct positive fourth powers. -/
namespace ThreePrimeResidual.Physical.Binary

theorem fourth_mean {p q z : ℚ} (P : 0<p) (Q : 0<q) (ne : p≠q)
    (H : p^4+q^4=2*z^2) : False := by
  have neq : p^4≠q^4 := fun h => ne ((pow_left_inj₀ P.le Q.le (by decide : (4:ℕ)≠0)).mp h)
  have D : ((p^4-q^4)/2)^2=z^4-(p*q)^4 := by
    linear_combination (p^4+q^4+2*z^2)/4*H
  have gt : (p*q)^4<z^4 := by have := sq_pos_of_ne_zero (div_ne_zero (sub_ne_zero.mpr neq) (by norm_num : (2:ℚ)≠0)); linarith
  exact MagicSquareNoncongruentAxis.fourth_power_difference_not_square (mul_pos P Q).ne' gt
    ((isSquare_iff_exists_sq _).mpr ⟨_,D.symm⟩)

#print axioms fourth_mean
end ThreePrimeResidual.Physical.Binary
