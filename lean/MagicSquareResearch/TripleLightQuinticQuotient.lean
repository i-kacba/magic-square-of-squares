import MagicSquareResearch.TripleLightAllHalfEdgeOrbit

/-! The involution quotient of the signed heavy-edge quintic. -/
namespace MagicSquareCenter.TripleLightQuinticQuotient
open TripleLightAllHalfEdge (quintic)

def leading (t : ℚ) : ℚ := 4*(t+2)^4
def trace (t : ℚ) : ℚ := 15*t^3+69*t^2+112*t+64
def constant (t : ℚ) : ℚ := 3*t+5
def quartic (t : ℚ) : ℚ := 25*t^4+158*t^3+385*t^2+424*t+176
def quad (t z : ℚ) : ℚ := leading t*z^2-trace t*z+constant t

theorem discriminant_factor (t : ℚ) :
    trace t ^ 2-4*leading t*constant t=(3*t+4)^2*quartic t := by
  unfold trace leading constant quartic
  ring

theorem substitution (t y : ℚ) :
    quintic (1:ℚ) (t*y) y = y*quad t (y^2) := by
  unfold quintic quad leading trace constant
  ring

theorem quotient_iff {x y : ℚ} (hy : y≠0) :
    quintic (1:ℚ) x y=0 ↔ quad (x/y) (y^2)=0 := by
  have E := substitution (x/y) y
  rw [div_mul_cancel₀ _ hy] at E
  rw [E,mul_eq_zero]
  simp [hy]

theorem y_zero {x : ℚ} (H : quintic (1:ℚ) x 0=0) :
    x=0 ∨ 5*x^2=1 := by
  have F : quintic (1:ℚ) x 0=3*x*(1-5*x^2) := by unfold quintic; ring
  rw [F,mul_eq_zero,mul_eq_zero] at H
  rcases H with (n|n)|n
  · norm_num at n
  · exact Or.inl n
  · exact Or.inr (by linarith)

theorem at_minus_two {z : ℚ} (H : quad (-2) z=0) : z=1/4 := by
  norm_num [quad,leading,trace,constant] at H
  linarith

theorem at_double_root {z : ℚ} (H : quad (-4/3) z=0) : z=9/8 := by
  have F : quad (-4/3) z=(64/81)*(z-9/8)^2 := by unfold quad leading trace constant; ring
  rw [F] at H
  have Z : (z-9/8)^2=0 := (mul_eq_zero.mp H).resolve_left (by norm_num)
  by_contra E
  exact (ne_of_gt (sq_pos_of_ne_zero (sub_ne_zero.mpr E))) Z

theorem square_completion (t z : ℚ) :
    (2*leading t*z-trace t)^2-(3*t+4)^2*quartic t=4*leading t*quad t z := by
  unfold quad leading trace quartic constant
  ring

/-- On the regular chart, the quartic and the signed reconstruction
are equivalent to the original quadratic. -/
theorem quartic_iff {t z : ℚ} (t2 : t≠-2) (t43 : t≠-4/3) :
    quad t z=0 ↔
    ∃ w : ℚ, w^2=quartic t ∧ z=(trace t+(3*t+4)*w)/(2*leading t) := by
  have a : leading t≠0 := by
    unfold leading
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (by intro h; apply t2; linarith))
  have b : 3*t+4≠0 := by intro h; apply t43; linarith
  have N : 2*leading t≠0 := mul_ne_zero (by norm_num) a
  constructor
  · intro H
    let w := (2*leading t*z-trace t)/(3*t+4)
    have E := square_completion t z
    rw [H,mul_zero] at E
    refine ⟨w,?_,?_⟩
    · unfold w
      rw [div_pow]
      exact (div_eq_iff (pow_ne_zero _ b)).mpr (by linear_combination E)
    · apply (eq_div_iff N).mpr
      unfold w
      rw [mul_comm (3*t+4),div_mul_cancel₀ _ b]
      ring
  · rintro ⟨w,W,Z⟩
    have H := (eq_div_iff N).mp Z
    have S : 2*leading t*z-trace t=(3*t+4)*w := by linear_combination H
    have E := square_completion t z
    rw [S,mul_pow,W,sub_self] at E
    exact (mul_eq_zero.mp E.symm).resolve_left (mul_ne_zero (by norm_num) a)

/-- The missing complementary square excludes the degenerate linear chart. -/
theorem minus_two_excluded {z : ℚ} (H : quad (-2) z=0) (comp : IsSquare (1-z)) : False := by
  obtain ⟨v,V⟩ := comp
  have E := at_minus_two H
  have three : IsSquare (3:ℚ) := ⟨2*v,by nlinarith only [V,E]⟩
  exact (by decide +kernel : ¬IsSquare (3:ℚ)) three

theorem double_root_excluded {z : ℚ} (H : quad (-4/3) z=0) (comp : IsSquare (1-z)) : False := by
  obtain ⟨v,V⟩ := comp
  have E := at_double_root H
  nlinarith only [V,E,sq_nonneg v]

#print axioms minus_two_excluded
#print axioms double_root_excluded

#print axioms discriminant_factor
#print axioms quotient_iff
#print axioms at_minus_two
#print axioms at_double_root
#print axioms quartic_iff
end MagicSquareCenter.TripleLightQuinticQuotient

