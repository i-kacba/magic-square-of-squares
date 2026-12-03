import MagicSquareResearch.Center

/-! Local alignment of the real coordinates for opposite-square pairs.
This is the circle arithmetic behind the prime-power balance obstruction. -/

namespace MagicSquareCenter

/-- The product of the opposite roots is an integral complementary coordinate. -/
theorem circle_of_pair {e : ℕ} {a : ℤ}
    (hm : PositiveSquare ((e : ℤ)^2-a)) (hp : PositiveSquare ((e : ℤ)^2+a)) :
    ∃ r : ℤ, 0 < r ∧ r^2 + a^2 = (e : ℤ)^4 := by
  obtain ⟨hl,x,hx⟩ := hm
  obtain ⟨hu,y,hy⟩ := hp
  have hx0 : (x : ℤ) ≠ 0 := by intro h; rw [hx,h] at hl; norm_num at hl
  have hy0 : (y : ℤ) ≠ 0 := by intro h; rw [hy,h] at hu; norm_num at hu
  refine ⟨(x : ℤ)*y, mul_pos (by omega) (by omega), ?_⟩
  have hh := congrArg₂ (· * ·) hx hy
  nlinarith only [hh]

/-- Orient one circle point relative to another. The determinant becomes
divisible by the full prime power in the common squared radius. -/
theorem orient_prime_power {p E X A Y B : ℤ} {n : ℕ}
    (hp : Prime p) (h2 : ¬p ∣ 2) (hA : ¬p ∣ A) (hY : ¬p ∣ Y)
    (hE : p^n ∣ E) (hX : X^2 + A^2 = E) (hB : Y^2 + B^2 = E) :
    ∃ R : ℤ, (R = X ∨ R = -X) ∧ p^n ∣ R*B - Y*A := by
  have fac : (X*B-Y*A)*(X*B+Y*A) = E*(B^2-A^2) := by
    linear_combination B^2*hX - A^2*hB
  have hd : p^n ∣ (X*B-Y*A)*(X*B+Y*A) := fac ▸ dvd_mul_of_dvd_left hE _
  by_cases hm : p ∣ X*B-Y*A
  · have hn : ¬ p ∣ X*B+Y*A := by
      intro hplus
      have hh := dvd_sub hplus hm
      have heq : X*B+Y*A-(X*B-Y*A) = 2*(Y*A) := by ring
      rw [heq] at hh
      exact (hp.dvd_or_dvd ((hp.dvd_or_dvd hh).resolve_left h2)).elim hY hA
    exact ⟨X,Or.inl rfl,hp.pow_dvd_of_dvd_mul_right _ hn hd⟩
  · have hh := hp.pow_dvd_of_dvd_mul_left _ hm hd
    refine ⟨-X,Or.inr rfl,?_⟩
    rw [show -X*B-Y*A = -(X*B+Y*A) by ring]
    exact dvd_neg.mpr hh

/-- A signed additive relation amongst unit offsets lifts to their oriented
complementary coordinates. This works for both the ordinary and weighted sum. -/
theorem lifted_relation {p E X Y Z A B C w : ℤ} {n : ℕ}
    (hp : Prime p) (h2 : ¬p ∣ 2) (hA : ¬p ∣ A) (hB : ¬p ∣ B)
    (hC : ¬p ∣ C) (hZ : ¬p ∣ Z) (hE : p^n ∣ E)
    (hX : X^2 + A^2 = E) (hY : Y^2 + B^2 = E) (hZC : Z^2 + C^2 = E)
    (rel : w*A+B+C=0) :
    ∃ U V : ℤ, (U = X ∨ U = -X) ∧ (V = Y ∨ V = -Y) ∧ p^n ∣ w*U+V+Z := by
  obtain ⟨U,hU,hu⟩ := orient_prime_power hp h2 hA hZ hE hX hZC
  obtain ⟨V,hV,hv⟩ := orient_prime_power hp h2 hB hZ hE hY hZC
  refine ⟨U,V,hU,hV,hp.pow_dvd_of_dvd_mul_right _ hC ?_⟩
  have eq : (w*U+V+Z)*C = (U*C-Z*A)*w + (V*C-Z*B) := by linear_combination Z*rel
  rw [eq]
  exact dvd_add (dvd_mul_of_dvd_left hu _) hv

/-- Three unit offsets whose oriented real coordinates are odd cannot
sum to zero in both coordinates. Their lifted relation gives a height bound. -/
theorem three_unit_bound {p m X Y Z A B C : ℤ} {n : ℕ}
    (hp : Prime p) (h2 : ¬p ∣ 2) (hA : ¬p ∣ A) (hB : ¬p ∣ B)
    (hC : ¬p ∣ C) (hZ : ¬p ∣ Z) (hE : p^n ∣ m^2)
    (hX : X^2 + A^2 = m^2) (hY : Y^2 + B^2 = m^2) (hZC : Z^2 + C^2 = m^2)
    (ox : Odd X) (oy : Odd Y) (oz : Odd Z) (hm : 0 < m)
    (rel : A+B+C=0) : p^n < 3*m := by
  obtain ⟨U,V,hU,hV,div⟩ := lifted_relation (w:=1) hp h2 hA hB hC hZ hE hX hY hZC (by simpa using rel)
  simp only [one_mul] at div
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
  obtain ⟨i,hi⟩ := ox
  obtain ⟨j,hj⟩ := oy
  obtain ⟨k,hk⟩ := oz
  have hn : U+V+Z ≠ 0 := by rcases hU with h|h <;> rcases hV with g|g <;> omega
  have bound : |U+V+Z| < 3*m := by
    rw [abs_lt]
    rcases hU with h|h <;> rcases hV with g|g <;> constructor <;> omega
  exact lt_of_le_of_lt (Int.le_of_dvd (abs_pos.mpr hn) (by rwa [dvd_abs])) bound

#print axioms three_unit_bound
#print axioms circle_of_pair
#print axioms orient_prime_power
#print axioms lifted_relation

end MagicSquareCenter
