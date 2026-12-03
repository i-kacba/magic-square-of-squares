import Mathlib

/-! Arithmetic for the three necessary corner curves. The isogeny
and torsion arguments are in ThreeRanks.md. -/

namespace MagicSquareThreeRanks

def rhs (a b x : ℚ) : ℚ := x*(x-a^2)*(x-b^2)

/-- A point with nonzero ordinate on the indicated cubic. -/
def NonzeroOrdinate (a b x y : ℚ) : Prop := y ≠ 0 ∧ y^2 = rhs a b x

/-- The two pairs of square entries in a centered square supply a point
of abscissa `v²`. -/
theorem point_from_square_pairs {a b v : ℚ} (hv : 0 < v) (ha : v < a) (hb : v < b)
    (hap : IsSquare (a+v)) (ham : IsSquare (a-v))
    (hbp : IsSquare (b+v)) (hbm : IsSquare (b-v)) :
    ∃ y : ℚ, NonzeroOrdinate a b (v^2) y := by
  obtain ⟨ap, hap⟩ := hap.exists_sq
  obtain ⟨am, ham⟩ := ham.exists_sq
  obtain ⟨bp, hbp⟩ := hbp.exists_sq
  obtain ⟨bm, hbm⟩ := hbm.exists_sq
  have hap0 : ap ≠ 0 := by intro h; simp [h] at hap; linarith
  have ham0 : am ≠ 0 := by intro h; simp [h] at ham; linarith
  have hbp0 : bp ≠ 0 := by intro h; simp [h] at hbp; linarith
  have hbm0 : bm ≠ 0 := by intro h; simp [h] at hbm; linarith
  refine ⟨v*ap*am*bp*bm, mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero hv.ne' hap0) ham0) hbp0) hbm0, ?_⟩
  have hea : v^2-a^2 = -(ap^2*am^2) := by rw [← hap, ← ham]; ring
  have heb : v^2-b^2 = -(bp^2*bm^2) := by rw [← hbp, ← hbm]; ring
  unfold rhs
  rw [hea, heb]
  ring

/-- The tangent at the indicated half of `(0,0)` over `ℚ(i)` has
square of slope `−(a+b)²`. Subtracting its square from the cubic
gives precisely the double intersection at `−a*b` and the zero root. -/
theorem half_zero_tangent (a b X : ℚ) :
    rhs a b (-(a*b)) = -(a*b*(a+b))^2 ∧
    rhs a b X + (a+b)^2*X^2 = X*(X+a*b)^2 := by
  unfold rhs
  constructor <;> ring

/-- Evaluation of a rational doubling tangent at a cubic root forces the
corresponding squareclass of the double to be trivial. -/
theorem tangent_root_difference_square {x d r L : ℚ} (hx : r ≠ x)
    (h : -(L^2) = (r-x)^2*(r-d)) : IsSquare (d-r) := by
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨L/(r-x), ?_⟩
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hx))).mpr
  linear_combination h

/-- A square difference of fourth powers would give a point on the
congruent-number curve of area one. -/
theorem fourth_difference_curve_point {a b c : ℚ} (hb : b ≠ 0)
    (h : c^2 = a^4-b^4) :
    (a*c/b^3)^2 = (a^2/b^2)*((a^2/b^2)^2-1) := by
  rw [div_pow, mul_pow, h]
  field_simp [hb]

theorem fourth_difference_nonzero_point {a b c : ℚ} (hb : 0 < b) (hab : b < a)
    (h : c^2 = a^4-b^4) :
    ∃ x y : ℚ, 1 < x ∧ y ≠ 0 ∧ y^2 = x*(x^2-1) := by
  have ha : 0 < a := hb.trans hab
  have hsq : b^2 < a^2 := pow_lt_pow_left₀ hab hb.le (by decide)
  have hf : b^4 < a^4 := pow_lt_pow_left₀ hab hb.le (by decide)
  have hc : c ≠ 0 := by intro hz; rw [hz] at h; linarith
  refine ⟨a^2/b^2, a*c/b^3, ?_,
    div_ne_zero (mul_ne_zero ha.ne' hc) (pow_ne_zero _ hb.ne'),
    fourth_difference_curve_point hb.ne' h⟩
  exact (lt_div_iff₀ (sq_pos_of_pos hb)).mpr (by simpa using hsq)

/-- Scaling the cubic roots by a common denominator rescales coordinates
by its square and cube. -/
theorem scale_point {a b x y d : ℚ} (hd : d ≠ 0)
    (h : NonzeroOrdinate a b x y) : NonzeroOrdinate (a/d) (b/d) (x/d^2) (y/d^3) := by
  refine ⟨div_ne_zero h.1 (pow_ne_zero _ hd), ?_⟩
  have hs : rhs (a/d) (b/d) (x/d^2) = rhs a b x / d^6 := by
    unfold rhs
    field_simp [hd]
  calc
    (y/d^3)^2 = y^2/d^6 := by rw [div_pow]; ring
    _ = _ := by rw [h.2, hs]

def witnessOffset : ℚ := 5544/7225

theorem witness_half_angle :
    witnessOffset = 4*(2/9 : ℚ)*(1-(2/9 : ℚ)^2)/(1+(2/9 : ℚ)^2)^2 ∧
    0 < witnessOffset ∧ witnessOffset < 1 ∧
    1-witnessOffset = (41/85 : ℚ)^2 ∧ 1+witnessOffset = (113/85 : ℚ)^2 := by
  norm_num [witnessOffset]

theorem three_scaled_points :
    NonzeroOrdinate 1681 7225 (4022984329/25) (207885195309792/125) ∧
    NonzeroOrdinate 1681 12769 82369 6068383104 ∧
    NonzeroOrdinate 7225 12769 (832610625625/3481) (378997345326600000/205379) := by
  norm_num [NonzeroOrdinate, rhs]

/-- All three normalized curves at the same corner have a rational point
with nonzero ordinate. -/
theorem three_normalized_points :
    (∃ x y, NonzeroOrdinate (1-witnessOffset) 1 x y) ∧
    (∃ x y, NonzeroOrdinate (1-witnessOffset) (1+witnessOffset) x y) ∧
    (∃ x y, NonzeroOrdinate 1 (1+witnessOffset) x y) := by
  obtain ⟨p, q, r⟩ := three_scaled_points
  have hlo : (1681 : ℚ)/7225 = 1-witnessOffset := by norm_num [witnessOffset]
  have hmid : (7225 : ℚ)/7225 = 1 := by norm_num
  have hhi : (12769 : ℚ)/7225 = 1+witnessOffset := by norm_num [witnessOffset]
  have p' := scale_point (d:=7225) (by norm_num) p
  have q' := scale_point (d:=7225) (by norm_num) q
  have r' := scale_point (d:=7225) (by norm_num) r
  rw [hlo, hmid] at p'
  rw [hlo, hhi] at q'
  rw [hmid, hhi] at r'
  exact ⟨⟨_, _, p'⟩, ⟨_, _, q'⟩, ⟨_, _, r'⟩⟩

#print axioms point_from_square_pairs
#print axioms half_zero_tangent
#print axioms tangent_root_difference_square
#print axioms fourth_difference_curve_point
#print axioms fourth_difference_nonzero_point
#print axioms scale_point
#print axioms witness_half_angle
#print axioms three_scaled_points
#print axioms three_normalized_points

end MagicSquareThreeRanks
