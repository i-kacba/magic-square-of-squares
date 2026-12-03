import MagicSquareResearch.AxisRankProgression

/-! The first formal-parameter digit of a physical axis endpoint difference
on the unscaled congruent-number curve. -/

namespace MagicSquareAxisRankPhysicalSecant

open MagicSquareAxisSecant (point)
open MagicSquareAxisRankProgression (E)
open MagicSquareCoupledAbscissa
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

def secantA (m u y y₀ : ℤ) : ℤ := (y+y₀)^2 - (m+u+m)*u^2

def secantB (m u y y₀ : ℤ) : ℤ :=
  (y+y₀)*((y+y₀)^2 - (2*(m+u)+m)*u^2) + y*u^3

/-- The chart `-X/Y` at infinity on the physical curve. -/
noncomputable def parameter {D : ℚ} : (E D).Point → ℚ
  | .zero => 0
  | .some x y _ => -x/y

def intPoint {D : ℤ} (hD : D ≠ 0) {x y : ℤ} (hy : y^2=x^3-D^2*x) :
    (E (D : ℚ)).Point :=
  point (by exact_mod_cast hD) (x := (x : ℚ)) (y := (y : ℚ)) (by exact_mod_cast hy)

private theorem some_of_coordinates {D x y x' y' : ℚ} (h : (E D).Nonsingular x y)
    (hx : x = x') (hy : y = y') : ∃ h', Point.some x y h = Point.some x' y' h' := by
  subst x'
  subst y'
  exact ⟨h, rfl⟩

/-- The actual Mathlib group difference, with its secant denominators cleared. -/
theorem physical_difference {D m u y y₀ : ℤ} (hD : D ≠ 0) (hu : u ≠ 0)
    (hy : y^2=(m+u)^3-D^2*(m+u)) (hy₀ : y₀^2=m^3-D^2*m) :
    ∃ h, intPoint hD hy - intPoint hD hy₀ =
      Point.some (((secantA m u y y₀ : ℤ) : ℚ)/(u : ℚ)^2)
        (-((secantB m u y y₀ : ℤ) : ℚ)/(u : ℚ)^3) h := by
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have hx : ((m+u : ℤ) : ℚ) ≠ (m : ℚ) := by exact_mod_cast (show m+u ≠ m by omega)
  have hsub : ((m+u : ℤ) : ℚ) - m = (u : ℚ) := by push_cast; ring
  unfold intPoint point
  rw [sub_eq_add_neg, neg_some, add_of_X_ne hx]
  have slope : (E (D : ℚ)).slope ((m+u : ℤ) : ℚ) (m : ℚ) (y : ℚ)
      ((E (D : ℚ)).negY (m : ℚ) (y₀ : ℚ)) = ((y : ℚ)+y₀)/u := by
    rw [slope_of_X_ne hx, hsub]
    simp [negY, E, SeedOrbit.curve]
  apply some_of_coordinates
  · rw [slope]
    simp [secantA, SeedOrbit.curve]
    field_simp [huq]
    ring
  · rw [slope]
    simp [addY, negY, secantB, SeedOrbit.curve]
    field_simp [huq]
    ring

theorem parameter_difference {D m u y y₀ : ℤ} (hD : D ≠ 0) (hu : u ≠ 0)
    (hy : y^2=(m+u)^3-D^2*(m+u)) (hy₀ : y₀^2=m^3-D^2*m)
    (hB : secantB m u y y₀ ≠ 0) :
    parameter (intPoint hD hy - intPoint hD hy₀) =
      (u : ℚ)*((secantA m u y y₀ : ℤ) : ℚ)/((secantB m u y y₀ : ℤ) : ℚ) := by
  obtain ⟨_, h⟩ := physical_difference hD hu hy hy₀
  rw [h, parameter]
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have hBq : (secantB m u y y₀ : ℚ) ≠ 0 := by exact_mod_cast hB
  field_simp [huq, hBq]

private theorem ordinate_factor {D m u y y₀ : ℤ}
    (hy : y^2=(m+u)^3-D^2*(m+u)) (hy₀ : y₀^2=m^3-D^2*m) :
    (y-y₀)*(y+y₀) = u*((m+u)^2+(m+u)*m+m^2-D^2) := by
  linear_combination hy - hy₀

/-- One of the two signs gives the same ordinate as the center modulo `p`. -/
theorem orient_ordinate {p : ℕ} [Fact p.Prime] {D m u y y₀ : ℤ}
    (hpu : (p : ℤ) ∣ u) (hy : y^2=(m+u)^3-D^2*(m+u)) (hy₀ : y₀^2=m^3-D^2*m) :
    ∃ z : ℤ, (z=y ∨ z= -y) ∧ z^2=(m+u)^3-D^2*(m+u) ∧ (p : ℤ) ∣ z-y₀ := by
  have h : (p : ℤ) ∣ (y-y₀)*(y+y₀) := by
    rw [ordinate_factor hy hy₀]
    exact hpu.mul_right _
  rcases Int.Prime.dvd_mul (Fact.out : p.Prime) h with h | h
  · exact ⟨y, Or.inl rfl, hy, Int.natCast_dvd.mpr h⟩
  · refine ⟨-y, Or.inr rfl, by simpa using hy, ?_⟩
    rw [show -y-y₀ = -(y+y₀) by ring, Int.dvd_neg]
    exact Int.natCast_dvd.mpr h

private theorem cast_two_ne_zero {p : ℕ} (hp : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdiv := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h)
  exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hdiv)

/-- After orientation the chord numerator `y+y₀` is a unit modulo `p`. -/
theorem ordinate_sum_unit {p : ℕ} [Fact p.Prime] (hp : 2 < p) {y y₀ : ℤ}
    (hy₀ : ¬ (p : ℤ) ∣ y₀) (hori : (p : ℤ) ∣ y-y₀) : ¬ (p : ℤ) ∣ y+y₀ := by
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hori
  push_cast at he
  have h2 := mul_ne_zero (cast_two_ne_zero hp)
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd y₀ p).mp hy₀)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, sub_eq_zero.mp he, ← two_mul]
  exact h2

/-- The sign chosen modulo `p` agrees with the center modulo all the powers
of `p` dividing the offset. -/
theorem oriented_ordinate_dvd {p s : ℕ} [Fact p.Prime] (hp : 2 < p) {D m u y y₀ : ℤ}
    (hy₀p : ¬ (p : ℤ) ∣ y₀) (hori : (p : ℤ) ∣ y-y₀) (hu : (p : ℤ)^s ∣ u)
    (hy : y^2=(m+u)^3-D^2*(m+u)) (hy₀ : y₀^2=m^3-D^2*m) : (p : ℤ)^s ∣ y-y₀ := by
  have hl := ordinate_sum_unit hp hy₀p hori
  have hcop : IsCoprime (p : ℤ) (y+y₀) := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast,
      (Fact.out : p.Prime).coprime_iff_not_dvd, ← Int.natCast_dvd]
    exact hl
  apply hcop.pow_left.dvd_of_dvd_mul_right
  rw [ordinate_factor hy hy₀]
  exact hu.mul_right _

/-- Reducing the cleared secant coefficients gives `A = ℓ²` and `B = ℓ³`. -/
theorem secant_residues {p : ℕ} {m u y y₀ : ℤ} (hpu : (p : ℤ) ∣ u) :
    (secantA m u y y₀ : ZMod p) = (y+y₀ : ZMod p)^2 ∧
      (secantB m u y y₀ : ZMod p) = (y+y₀ : ZMod p)^3 := by
  have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpu
  simp [secantA, secantB, hu, pow_succ, mul_assoc]

theorem secant_denominator_unit {p : ℕ} [Fact p.Prime] (hp : 2 < p) {m u y y₀ : ℤ}
    (hpu : (p : ℤ) ∣ u) (hy₀ : ¬ (p : ℤ) ∣ y₀) (hori : (p : ℤ) ∣ y-y₀) :
    ¬ (p : ℤ) ∣ secantB m u y y₀ := by
  have hl := mt (ZMod.intCast_zmod_eq_zero_iff_dvd (y+y₀) p).mp (ordinate_sum_unit hp hy₀ hori)
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, (secant_residues hpu).2]
  exact pow_ne_zero 3 (by simpa only [Int.cast_add] using hl)

/-- `2 y₀ t ≡ u` modulo `p^(2s)`, with the unit denominator cleared. -/
theorem first_digit_congruence {p s : ℕ} [Fact p.Prime] (hp : 2 < p) {D m u y y₀ : ℤ}
    (hy₀p : ¬ (p : ℤ) ∣ y₀) (hori : (p : ℤ) ∣ y-y₀) (hu : (p : ℤ)^s ∣ u)
    (hy : y^2=(m+u)^3-D^2*(m+u)) (hy₀ : y₀^2=m^3-D^2*m) :
    (p : ℤ)^(2*s) ∣ 2*y₀*(u*secantA m u y y₀) - u*secantB m u y y₀ := by
  have hy' := oriented_ordinate_dvd hp hy₀p hori hu hy hy₀
  let l := y+y₀
  have h₁ : 2*y₀*(u*secantA m u y y₀) - u*secantB m u y y₀ =
      u*((-(y-y₀))*l^2 + u^2*(l*(2*(m+u)+m) - 2*y₀*(m+u+m) - y*u)) := by
    simp only [secantA, secantB, l]
    ring
  have hu₂ : (p : ℤ)^s ∣ u^2 := by rw [sq]; exact hu.mul_right _
  rw [h₁, two_mul, pow_add]
  exact mul_dvd_mul hu (dvd_add ((Int.dvd_neg.mpr hy').mul_right _) (hu₂.mul_right _))

/-- The residue of `t/p^s` when `u=p^s*k`, obtained from its unit-denominator fraction. -/
noncomputable def digit (p : ℕ) [Fact p.Prime] (m u y y₀ k : ℤ) : ZMod p :=
  (k : ZMod p)*(secantA m u y y₀ : ZMod p)/(secantB m u y y₀ : ZMod p)

theorem normalized_digit {p : ℕ} [Fact p.Prime] (hp : 2 < p) {m u y y₀ k : ℤ}
    (hpu : (p : ℤ) ∣ u) (hy₀ : ¬ (p : ℤ) ∣ y₀) (hori : (p : ℤ) ∣ y-y₀) :
    digit p m u y y₀ k = (k : ZMod p)/(2*(y₀ : ZMod p)) := by
  have hsign := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hori
  push_cast at hsign
  have hl : (y+y₀ : ZMod p) = 2*(y₀ : ZMod p) := by rw [sub_eq_zero.mp hsign, two_mul]
  have hn := mul_ne_zero (cast_two_ne_zero hp)
    (mt (ZMod.intCast_zmod_eq_zero_iff_dvd y₀ p).mp hy₀)
  obtain ⟨hA, hB⟩ := secant_residues (m := m) (y := y) (y₀ := y₀) hpu
  rw [digit, hA, hB, hl]
  field_simp [hn]

/-- Tie the unit-denominator fraction used for the digit to the actual
point parameter at depth `s`. -/
theorem normalized_parameter {p s : ℕ} [Fact p.Prime] (hp : 2 < p) {D m u y y₀ k : ℤ}
    (hD : D ≠ 0) (hu : u ≠ 0) (hpu : (p : ℤ) ∣ u) (hk : u = (p : ℤ)^s*k)
    (hy₀p : ¬ (p : ℤ) ∣ y₀) (hori : (p : ℤ) ∣ y-y₀)
    (hy : y^2=(m+u)^3-D^2*(m+u)) (hy₀ : y₀^2=m^3-D^2*m) :
    parameter (intPoint hD hy - intPoint hD hy₀)/(p : ℚ)^s =
      ((k*secantA m u y y₀ : ℤ) : ℚ)/(secantB m u y y₀ : ℚ) := by
  have hB : secantB m u y y₀ ≠ 0 := fun h =>
    secant_denominator_unit hp hpu hy₀p hori (h ▸ dvd_zero _)
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have huq : (u : ℚ) = (p : ℚ)^s*k := by exact_mod_cast hk
  rw [parameter_difference hD hu hy hy₀ hB, huq, Int.cast_mul]
  have hBq : (secantB m u y y₀ : ℚ) ≠ 0 := by exact_mod_cast hB
  field_simp [hBq, pow_ne_zero s hpq]

theorem opposite_digits {p : ℕ} [Fact p.Prime] (hp : 2 < p) {m S ym yp y₀ k : ℤ}
    (hS : (p : ℤ) ∣ S) (hk : ¬ (p : ℤ) ∣ k) (hy₀ : ¬ (p : ℤ) ∣ y₀)
    (hm : (p : ℤ) ∣ ym-y₀) (hpp : (p : ℤ) ∣ yp-y₀) :
    digit p m (-S) ym y₀ (-k) = -digit p m S yp y₀ k ∧ digit p m S yp y₀ k ≠ 0 := by
  rw [normalized_digit hp (Int.dvd_neg.mpr hS) hy₀ hm, normalized_digit hp hS hy₀ hpp]
  exact ⟨by simp only [Int.cast_neg, neg_div], div_ne_zero (mt (ZMod.intCast_zmod_eq_zero_iff_dvd k p).mp hk)
    (mul_ne_zero (cast_two_ne_zero hp) (mt (ZMod.intCast_zmod_eq_zero_iff_dvd y₀ p).mp hy₀))⟩

/-- At the exact depth of the step, the two oriented physical endpoint differences
have opposite, nonzero digits. The rational equalities identify their fractions. -/
theorem physical_opposite_digits {p s : ℕ} [Fact p.Prime] (hp : 2 < p) (hs : 0 < s)
    {D m S ym yp y₀ k : ℤ} (hD : D ≠ 0) (hS : S ≠ 0) (hstep : S = (p : ℤ)^s*k)
    (hk : ¬ (p : ℤ) ∣ k) (hy₀p : ¬ (p : ℤ) ∣ y₀)
    (hm : (p : ℤ) ∣ ym-y₀) (hpp : (p : ℤ) ∣ yp-y₀)
    (hym : ym^2=(m+(-S))^3-D^2*(m+(-S))) (hyp : yp^2=(m+S)^3-D^2*(m+S))
    (hy₀ : y₀^2=m^3-D^2*m) :
    parameter (intPoint hD hym - intPoint hD hy₀)/(p : ℚ)^s =
        (((-k)*secantA m (-S) ym y₀ : ℤ) : ℚ)/(secantB m (-S) ym y₀ : ℚ) ∧
      parameter (intPoint hD hyp - intPoint hD hy₀)/(p : ℚ)^s =
        ((k*secantA m S yp y₀ : ℤ) : ℚ)/(secantB m S yp y₀ : ℚ) ∧
      digit p m (-S) ym y₀ (-k) = -digit p m S yp y₀ k ∧ digit p m S yp y₀ k ≠ 0 := by
  have hdiv : (p : ℤ) ∣ S := by
    rw [hstep]
    exact (dvd_pow_self _ hs.ne').mul_right _
  have hneg : -S = (p : ℤ)^s*(-k) := by rw [hstep, mul_neg]
  exact ⟨normalized_parameter hp hD (neg_ne_zero.mpr hS) (Int.dvd_neg.mpr hdiv) hneg
    hy₀p hm hym hy₀, normalized_parameter hp hD hS hdiv hstep hy₀p hpp hyp hy₀,
    opposite_digits hp hdiv hk hy₀p hm hpp⟩

#print axioms physical_difference
#print axioms parameter_difference
#print axioms orient_ordinate
#print axioms oriented_ordinate_dvd
#print axioms secant_denominator_unit
#print axioms first_digit_congruence
#print axioms normalized_parameter
#print axioms physical_opposite_digits

end MagicSquareAxisRankPhysicalSecant
