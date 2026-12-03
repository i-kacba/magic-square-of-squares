import MagicSquareResearch.WitnessOffsetRatioFixed
import MagicSquareResearch.Ratio120DescentDyadic

/-! The two translations needed for explicit descent at the fixed offset. -/
namespace MagicSquares.Witness.OffsetRatio.Fixed120

private theorem dup_residual {x y : ℚ} (h : fixedE x y) (hy : y ≠ 0) :
    Dup x - 28561 = (((x-28561)^2-20111^2)/(2*y))^2 := by
  have hn : x*(x-14400)*(x-28561) ≠ 0 := h ▸ pow_ne_zero _ hy
  obtain ⟨hl, hb⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hx, ha⟩ := mul_ne_zero_iff.mp hl
  have he : 4*x*(x-14400)*(x-28561) = (2*y)^2 := by
    unfold fixedE at h
    linear_combination -4*h
  rw [dup_sub_top hx ha hb, div_pow, he]

/-- The order-two translation at the zero root preserves the doubled abscissa. -/
theorem dup_inversion {x : ℚ} (hx : x ≠ 0) (ha : x-14400 ≠ 0) (hb : x-28561 ≠ 0) :
    Dup (14400*28561/x) = Dup x := by
  unfold Dup
  have h1 : (14400*28561/x : ℚ)-14400 = -14400*(x-28561)/x := by
    field_simp
    ring
  have h2 : (14400*28561/x : ℚ)-28561 = -28561*(x-14400)/x := by
    field_simp
    ring
  rw [h1,h2]
  field_simp [hx,ha,hb]
  ring

/-- Translation using the point at abscissa 48672 changes class 2 to class 1.
The doubled abscissae are reciprocal after subtracting the top root. -/
theorem translate_four {x y p : ℚ} (hx : 28561 < x) (hne : x ≠ 48672)
    (hp : x = 2*p^2) (hy : fixedE x y) (hy0 : y ≠ 0) :
    ∃ z w : ℚ, IsSquare z ∧ fixedE z w ∧ w ≠ 0 ∧
      (Dup x-28561)*(Dup z-28561) = 20111^2 := by
  let c : ℚ := 20111
  let s : ℚ := 288
  let t := x-28561
  have ht : 0 < t := by dsimp [t]; linarith
  have htc : t-c ≠ 0 := by
    intro h
    apply hne
    dsimp [t,c] at h
    linarith
  let k := (y-s*t)/(t-c)
  have hyLine : y = (s+k)*t-c*k := by
    dsimp only [k]
    field_simp
    ring
  have hcurve : y^2 = t*((t-c)^2+s^2*t) := by
    dsimp [t,c,s]
    unfold fixedE at hy
    linear_combination hy
  have hrel : (t-c)*k^2+2*s*t*k = t*(t-c) := by
    apply (mul_right_inj' htc).mp
    rw [hyLine] at hcurve
    linear_combination hcurve
  let u := k^2+2*s*k+c-t
  let w := (s+k)*u-c*k
  have hsum : t+u = k^2+2*s*k+c := by dsimp only [u]; ring
  have hprod : t*u = c*k^2 := by dsimp only [u]; linear_combination hrel
  have factorization (z : ℚ) :
      z*((z-c)^2+s^2*z) - ((s+k)*z-c*k)^2 =
        (z-c)*(z^2-(t+u)*z+t*u) := by
    rw [hsum,hprod]
    ring
  have hwCurve : w^2 = u*((u-c)^2+s^2*u) := by
    dsimp only [w]
    linear_combination -factorization u
  have hpoint : fixedE (u+28561) w := by
    unfold fixedE
    dsimp [c,s] at hwCurve
    linear_combination hwCurve
  have hlineprod : y*w = -c*s*k*(k^2+s*k+c) := by
    rw [hyLine]
    dsimp only [w]
    calc
      _ = (s+k)^2*(t*u) - c*k*(s+k)*(t+u) + (c*k)^2 := by ring
      _ = _ := by rw [hsum,hprod]; ring
  have hdisc : (t^2-c^2)*(u^2-c^2) = 4*c*y*w := by
    calc
      _ = (t*u+c^2)^2-c^2*(t+u)^2 := by ring
      _ = 4*c*(y*w) := by rw [hlineprod,hsum,hprod]; ring
      _ = _ := by ring
  have hw0 : w ≠ 0 := by
    intro h
    have d : t^2-c^2 ≠ 0 := by
      rw [show t^2-c^2=(t-c)*(t+c) by ring]
      exact mul_ne_zero htc (by positivity)
    have hmul : (t^2-c^2)*(u^2-c^2) = 0 := by simpa [h] using hdisc
    have hu := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left d)
    rcases eq_or_eq_neg_of_sq_eq_sq u c hu with hu | hu <;>
      norm_num [h,hu,c,s] at hwCurve
  have hclass : (t+28561)*(c+28561)*(u+28561) = ((s+k)*28561+c*k)^2 := by
    calc
      _ = (c+28561)*(t*u+28561*(t+u)+28561^2) := by ring
      _ = _ := by rw [hsum,hprod]; norm_num [c,s]; ring
  have hp0 : p ≠ 0 := by
    intro h
    norm_num [hp,h] at hx
  have hzSquare : IsSquare (u+28561) := by
    apply (isSquare_iff_exists_sq _).mpr
    refine ⟨((s+k)*28561+c*k)/(2*p*156), ?_⟩
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) hp0)
      (by norm_num)))).mpr
    have htClass : t+28561=2*p^2 := by dsimp [t]; linarith only [hp]
    rw [htClass, show c+28561=2*(156:ℚ)^2 by norm_num [c]] at hclass
    linear_combination hclass
  refine ⟨u+28561,w,hzSquare,hpoint,hw0,?_⟩
  rw [dup_residual hy hy0, dup_residual hpoint hw0, ← mul_pow, div_mul_div_comm]
  have hdiv :
      ((x-28561)^2-20111^2)*((u+28561-28561)^2-20111^2)/((2*y)*(2*w)) = 20111 := by
    apply (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num) hy0)
      (mul_ne_zero (by norm_num) hw0))).mpr
    dsimp [t,c] at hdisc
    linear_combination hdisc
  rw [hdiv]

#print axioms dup_inversion
#print axioms translate_four

end MagicSquares.Witness.OffsetRatio.Fixed120
