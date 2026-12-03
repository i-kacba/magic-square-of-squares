import MagicSquareResearch.PrimePower
import MagicSquareResearch.Products

/-! The weighted branch of the prime-power balance obstruction. -/

namespace MagicSquareCenter

/-- If the offsets A, B and C are units at p and 2A+B+C=0, their
signed complementary coordinates have a nonzero even lifted sum. -/
theorem weighted_unit_bound {p m X Y Z A B C : ℤ} {n : ℕ}
    (hp : Prime p) (h2 : ¬p ∣ 2) (hA : ¬p ∣ A) (hB : ¬p ∣ B)
    (hC : ¬p ∣ C) (hZ : ¬p ∣ Z) (hE : p^n ∣ m^2)
    (hX : X^2 + A^2 = m^2) (hY : Y^2 + B^2 = m^2) (hZC : Z^2 + C^2 = m^2)
    (oy : Odd Y) (oz : Odd Z) (hm : 0 < m) (different : B ≠ C)
    (rel : 2*A+B+C=0) : p^n < 2*m := by
  obtain ⟨U,V,hU,hV,div⟩ := lifted_relation hp h2 hA hB hC hZ hE hX hY hZC rel
  have u2 : U^2 = X^2 := by rcases hU with h|h <;> simp [h]
  have v2 : V^2 = Y^2 := by rcases hV with h|h <;> simp [h]
  have nz : 2*U+V+Z ≠ 0 := by
    intro eq
    have H : (V-Z)^2+(B-C)^2=0 := by
      linear_combination 2*(hY+v2) + 2*hZC - 4*(hX+u2) - (V+Z-2*U)*eq - (B+C-2*A)*rel
    nlinarith [sq_nonneg (V-Z),sq_pos_of_ne_zero (sub_ne_zero.mpr different)]
  obtain ⟨j,hj⟩ := oy
  obtain ⟨k,hk⟩ := oz
  have even : 2 ∣ 2*U+V+Z := by
    rcases hV with h|h
    · use U+j+k+1; omega
    · use U-j+k; omega
  obtain ⟨v,hv⟩ := even
  have dv : p^n ∣ v := hp.pow_dvd_of_dvd_mul_left _ h2 (hv ▸ div)
  have vn : v ≠ 0 := by omega
  have inside {x t : ℤ} (ht : ¬p ∣ t) (hx : x^2+t^2=m^2) : -m < x ∧ x < m := by
    have tn : t ≠ 0 := fun h => ht (h ▸ dvd_zero p)
    have hlt : x^2 < m^2 := by nlinarith [sq_pos_of_ne_zero tn]
    constructor
    · by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ -m-x by omega) (show 0 ≤ m-x by omega)]
    · by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ x-m by omega) (show 0 ≤ x+m by omega)]
  have bx := inside hA hX
  have by' := inside hB hY
  have bz := inside hC hZC
  have bound : |v| < 2*m := by
    rw [abs_lt]
    rcases hU with h|h <;> rcases hV with g|g <;> constructor <;> omega
  exact lt_of_le_of_lt (Int.le_of_dvd (abs_pos.mpr vn) (by rwa [dvd_abs])) bound

#print axioms weighted_unit_bound

end MagicSquareCenter
