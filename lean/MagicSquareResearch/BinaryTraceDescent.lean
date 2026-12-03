import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! The two rational Weierstrass models used in the class 17 trace argument. -/
namespace BinaryTraceDescent

open WeierstrassCurve

def model {R : Type*} [CommRing R] (d : R) : WeierstrassCurve R :=
  ⟨0, d, 0, 2 * d^2, d^3⟩

theorem discriminant {R : Type*} [CommRing R] (d : R) :
    (model d).Δ = -368 * d^6 := by
  simp only [model, Δ, b₂, b₄, b₆, b₈]
  ring

instance rationalElliptic (d : ℚ) [NeZero d] : (model d).IsElliptic where
  isUnit := by
    rw [discriminant, isUnit_iff_ne_zero]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (NeZero.ne d))

theorem equation {R : Type*} [CommRing R] (d x y : R) :
    (model d).toAffine.Equation x y ↔ y^2 = x^3 + d * (x+d)^2 := by
  rw [Affine.equation_iff]
  change y^2 + 0*x*y + 0*y = x^3+d*x^2+(2*d^2)*x+d^3 ↔ _
  ring_nf

theorem twist_identity {R : Type*} [CommRing R] (d t : R) :
    (d*t)^3 + d*(d*t+d)^2 = d^3*(t^3+(t+1)^2) := by ring

private theorem cast_pair_ne_zero (p : ℕ) [NeZero p] (hp : 1 < p) (t : ℚ) :
    ¬((t.num : ZMod p) = 0 ∧ (t.den : ZMod p) = 0) := by
  rintro ⟨n,d⟩
  have n' : p ∣ t.num.natAbs :=
    Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp n)
  have d' : p ∣ t.den := (ZMod.natCast_eq_zero_iff _ _).mp d
  have hd := Nat.dvd_gcd n' d'
  rw [t.reduced.gcd_eq_one] at hd
  exact (not_le_of_gt hp) (Nat.le_of_dvd Nat.one_pos hd)

private theorem homogeneous_no_root (a b c e : ℤ) {p : ℕ} [NeZero p]
    (hp : 1 < p)
    (local_test : ∀ u v : ZMod p,
      a*u^3 + b*u^2*v + c*u*v^2 + e*v^3 = 0 → u = 0 ∧ v = 0)
    (t : ℚ) : (a:ℚ)*t^3 + b*t^2 + c*t + e ≠ 0 := by
  intro root
  have den : (t.den : ℚ) ≠ 0 := by exact_mod_cast t.den_ne_zero
  have cleared : (a:ℚ)*(t.num:ℚ)^3 + b*(t.num:ℚ)^2*(t.den:ℚ) +
      c*(t.num:ℚ)*(t.den:ℚ)^2 + e*(t.den:ℚ)^3 = 0 := by
    rw [← Rat.num_div_den t] at root
    field_simp [den] at root
    linear_combination root
  have intEq : a*t.num^3 + b*t.num^2*(t.den:ℤ) + c*t.num*(t.den:ℤ)^2 +
      e*(t.den:ℤ)^3 = 0 := by exact_mod_cast cleared
  have modEq : ((a*t.num^3 + b*t.num^2*(t.den:ℤ) + c*t.num*(t.den:ℤ)^2 +
      e*(t.den:ℤ)^3 : ℤ) : ZMod p) = (0:ℤ) := congrArg (fun z : ℤ => (z:ZMod p)) intEq
  push_cast at modEq
  exact cast_pair_ne_zero p hp t (local_test _ _ modEq)

theorem normalized_cubic_no_root (t : ℚ) : t^3+(t+1)^2 ≠ 0 := by
  have H := homogeneous_no_root 1 1 2 1 (p:=2) (by decide) (by decide) t
  convert H using 1
  push_cast
  ring

theorem normalized_flex_cubic_no_root (t : ℚ) : 3*t^3+4*t^2+12*t+12 ≠ 0 := by
  have H := homogeneous_no_root 3 4 12 12 (p:=7) (by decide) (by decide) t
  convert H using 1
  norm_num

theorem ordinate_ne_zero {d x y : ℚ} (hd : d ≠ 0)
    (h : y^2 = x^3+d*(x+d)^2) : y ≠ 0 := by
  intro hy
  have X : x = d*(x/d) := by
    rw [mul_comm, div_mul_cancel₀ _ hd]
  have H := h
  rw [hy, zero_pow (by decide), X, twist_identity] at H
  exact normalized_cubic_no_root (x/d)
    ((mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ hd))

private theorem dbl {d x y : ℚ} [NeZero d]
    (h : (model d).toAffine.Equation x y) :
    Affine.Point.mk h + Affine.Point.mk h =
      .some _ _ (Affine.nonsingular_add (Affine.equation_iff_nonsingular.mp h)
        (Affine.equation_iff_nonsingular.mp h)
        (fun H => ordinate_ne_zero (NeZero.ne d) ((equation d x y).mp h)
          (by
            have hy := H.2
            simp [model, Affine.negY] at hy
            linarith))) := by
  unfold Affine.Point.mk
  apply Affine.Point.add_some
  rintro ⟨_, H⟩
  apply ordinate_ne_zero (NeZero.ne d) ((equation d x y).mp h)
  simp [model, Affine.negY] at H
  linarith

theorem three_torsion_x_zero {d x y : ℚ} [NeZero d]
    (h : (model d).toAffine.Equation x y)
    (k : 3 • (Affine.Point.mk h) = 0) : x = 0 := by
  have hEq := (equation d x y).mp h
  have y0 := ordinate_ne_zero (NeZero.ne d) hEq
  have neg_ne : y ≠ (model d).toAffine.negY x y := by
    simp [model, Affine.negY]
    exact fun H => y0 (by linarith)
  have k' : Affine.Point.mk h + Affine.Point.mk h = -Affine.Point.mk h := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [three_nsmul, add_assoc] using k
  rw [dbl h] at k'
  change Affine.Point.some _ _ _ = -(Affine.Point.some x y _) at k'
  rw [Affine.Point.neg_some, Affine.Point.some.injEq] at k'
  have kx := k'.1
  rw [Affine.addX, Affine.slope_of_Y_ne rfl neg_ne] at kx
  have M : ((3*x^2+2*d*x+2*d^2)/(2*y))^2 = 3*x+d := by
    simp [model, Affine.negY] at kx
    rw [← two_mul y] at kx
    linarith only [kx]
  have square : (3*x^2+2*d*x+2*d^2)^2 = (3*x+d)*(2*y)^2 := by
    rw [div_pow] at M
    exact (div_eq_iff (pow_ne_zero _ (mul_ne_zero (by norm_num) y0))).mp M
  have fact : x * (3*x^3+4*d*x^2+12*d^2*x+12*d^3) = 0 := by
    linear_combination -square - 4*(3*x+d)*hEq
  rcases mul_eq_zero.mp fact with H | H
  · exact H
  · have X : x = d*(x/d) := by
      rw [mul_comm, div_mul_cancel₀ _ (NeZero.ne d)]
    have H' : d^3*(3*(x/d)^3+4*(x/d)^2+12*(x/d)+12) = 0 := by
      calc
        _ = 3*(d*(x/d))^3+4*d*(d*(x/d))^2+12*d^2*(d*(x/d))+12*d^3 := by ring
        _ = 0 := by rwa [← X]
    exact False.elim (normalized_flex_cubic_no_root (x/d)
      ((mul_eq_zero.mp H').resolve_left (pow_ne_zero _ (NeZero.ne d))))

theorem one_ordinate {y : ℚ} (h : y^2 = 0^3+(0+1)^2) : y = 1 ∨ y = -1 := by
  have H : (y-1)*(y+1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp H with H | H <;> [left; right] <;> linarith

theorem one_of_exponent_three
    (exp : ∀ P : (model (1:ℚ)).toAffine.Point, 3 • P = 0)
    {x y : ℚ} (h : y^2 = x^3+(x+1)^2) : x = 0 ∧ (y = 1 ∨ y = -1) := by
  have h' : (model (1:ℚ)).toAffine.Equation x y :=
    (equation 1 x y).mpr (by simpa using h)
  have X := three_torsion_x_zero h' (exp (.mk h'))
  subst x
  exact ⟨rfl, one_ordinate h⟩

local instance : NeZero (-5:ℚ) := ⟨by norm_num⟩

theorem minus_five_of_exponent_three
    (exp : ∀ P : (model (-5:ℚ)).toAffine.Point, 3 • P = 0)
    {x y : ℚ} (h : y^2 = x^3-5*(x-5)^2) : False := by
  have h' : (model (-5:ℚ)).toAffine.Equation x y :=
    (equation (-5) x y).mpr (by linear_combination h)
  have X := three_torsion_x_zero h' (exp (.mk h'))
  subst x
  nlinarith only [h, sq_nonneg y]


theorem one_plus_point : (model (1:ℚ)).toAffine.Equation 0 1 :=
  (equation 1 0 1).mpr (by norm_num)

theorem one_minus_point : (model (1:ℚ)).toAffine.Equation 0 (-1) :=
  (equation 1 0 (-1)).mpr (by norm_num)

/-- The affine point at (0, 1) has exact order three. -/
theorem one_plus_exact_three :
    Affine.Point.mk one_plus_point ≠ 0 ∧ 3 • Affine.Point.mk one_plus_point = 0 := by
  let P := Affine.Point.mk one_plus_point
  have neq : (1:ℚ) ≠ (model (1:ℚ)).toAffine.negY 0 1 := by
    norm_num [model, Affine.negY]
  have S : (model (1:ℚ)).toAffine.slope 0 0 1 1 = 1 := by
    rw [Affine.slope_of_Y_ne rfl neq]
    norm_num [model, Affine.negY]
  have PP : P + P = -P := by
    dsimp only [P]
    rw [dbl]
    change Affine.Point.some _ _ _ = -(Affine.Point.some 0 1 _)
    rw [Affine.Point.neg_some, Affine.Point.some.injEq, S]
    norm_num [Affine.addY, model, Affine.negY]
  refine ⟨Affine.Point.some_ne_zero _, ?_⟩
  change 3 • P = 0
  rw [three_nsmul, ← add_assoc, PP, neg_add_cancel]

theorem minus_five_no_affine_three_torsion {x y : ℚ}
    (h : (model (-5:ℚ)).toAffine.Equation x y) :
    3 • Affine.Point.mk h ≠ 0 := by
  intro K
  have X := three_torsion_x_zero h K
  have E := (equation (-5) x y).mp h
  subst x
  nlinarith only [E, sq_nonneg y]

#print axioms one_plus_exact_three
#print axioms minus_five_no_affine_three_torsion
#print axioms discriminant
#print axioms ordinate_ne_zero
#print axioms three_torsion_x_zero
#print axioms one_of_exponent_three
#print axioms minus_five_of_exponent_three
end BinaryTraceDescent

