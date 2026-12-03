import MagicSquareResearch.AxisRankHeightLimit
import MagicSquareResearch.SeedOrbitGroupLaw

/-! The integer duplication recurrence computes the doubling orbit in the
group of rational points of y² = x³ − n²x. For P = (x,y) with y ≠ 0, the
reduced normalized abscissa x(2^j P)/n, j ≥ 1, has numerator and denominator
equal to the j-th iterate from |num(x/n)| and den(x/n). The abscissa x may
be negative. -/

namespace AxisRankHeightOrbit

open AxisRankDuplication
open MagicSquareCoupledAbscissa.SeedOrbit
open WeierstrassCurve.Affine
open Filter
open scoped Topology

private theorem eqn {n : ℕ} {x y : ℚ} (h : (curve (-(n:ℚ)^2)).Nonsingular x y) :
    y^2 = x*(x^2-(n:ℚ)^2) := by
  have E := ((curve (-(n:ℚ)^2)).equation_iff x y).mp h.1
  simp [curve] at E
  linear_combination E

/-- A rational solution with n > 0 is a nonsingular point. -/
theorem nonsingular_of_curve {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (e : y^2 = x^3-(n:ℚ)^2*x) : (curve (-(n:ℚ)^2)).Nonsingular x y := by
  have hk : -(n:ℚ)^2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 (by exact_mod_cast hn.ne'))
  let _ := curve_elliptic hk
  apply (curve (-(n:ℚ)^2)).equation_iff_nonsingular.mp
  rw [equation_iff]
  simp [curve]
  linear_combination e

/-- `double_xRep` at a finite point with y ≠ 0: the double is finite. -/
private theorem double_some {n : ℕ} {x y : ℚ} (h : (curve (-(n:ℚ)^2)).Nonsingular x y)
    (hy : y ≠ 0) :
    ∃ x' y' h', Point.some x y h + Point.some x y h = Point.some x' y' h' ∧
      (x^2+(n:ℚ)^2)^2 = 4*y^2*x' := by
  have D := double_xRep (-(n:ℚ)^2) (Point.some x y h)
  have E := eqn h
  rcases hQ : Point.some x y h + Point.some x y h with _ | ⟨x', y', h'⟩
  · have z : (Point.zero : (curve (-(n:ℚ)^2)).Point).xRep = ![1,0] := rfl
    rw [hQ, z, Point.xRep_some] at D
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at D
    have y0 : y^2 = 0 := by linear_combination E - (1/4:ℚ)*D
    exact absurd ((pow_eq_zero_iff two_ne_zero).mp y0) hy
  · refine ⟨x', y', h', rfl, ?_⟩
    rw [hQ, Point.xRep_some, Point.xRep_some] at D
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at D
    linear_combination D - 4*x'*E

/-- For x/n = a/b, the signed area a·b·(a² − b²) equals b⁴y²/n³ > 0. It is
the triangle area of |a| and b, which absorbs a negative x. -/
private theorem start {n : ℕ} (hn : 0 < n) {x y : ℚ} (E : y^2 = x*(x^2-(n:ℚ)^2))
    (hy : y ≠ 0) {a : ℤ} {b : ℕ} (hb : 0 < b) (hq : (a:ℚ)/b = x/n) :
    x*b = n*a ∧ 0 < a*(b:ℤ)*(a^2-(b:ℤ)^2) ∧
      ((area a.natAbs b : ℕ) : ℤ) = a*(b:ℤ)*(a^2-(b:ℤ)^2) ∧
      0 < a.natAbs ∧ a.natAbs ≠ b := by
  have nq : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have bq : (0:ℚ) < b := by exact_mod_cast hb
  have hxB : x*b = n*a := by
    rw [div_eq_div_iff bq.ne' nq] at hq
    linear_combination -hq
  have hS : (n:ℚ)^3*(a*b*(a^2-b^2)) = b^4*y^2 := by
    linear_combination (-(b:ℚ)^4)*E - b*((x*b)^2+x*b*(n*a)+(n*a)^2-n^2*b^2)*hxB
  have Sq : (0:ℚ) < a*b*(a^2-b^2) := by
    have y2 : (0:ℚ) < y^2 := lt_of_le_of_ne (sq_nonneg y)
      (fun e => hy ((pow_eq_zero_iff two_ne_zero).mp e.symm))
    have n3 : (0:ℚ) < (n:ℚ)^3 := pow_pos (by exact_mod_cast hn) 3
    have p : (0:ℚ) < (n:ℚ)^3*(a*b*(a^2-b^2)) := by
      rw [hS]
      exact mul_pos (pow_pos bq 4) y2
    nlinarith
  have Sz : 0 < a*(b:ℤ)*(a^2-(b:ℤ)^2) := by exact_mod_cast Sq
  have areaZ : ((area a.natAbs b : ℕ) : ℤ) = a*(b:ℤ)*(a^2-(b:ℤ)^2) := by
    rw [area_eq_natAbs]
    exact Int.natAbs_of_nonneg Sz.le
  have pos : 0 < area a.natAbs b := by
    have : (0:ℤ) < (area a.natAbs b : ℕ) := by rw [areaZ]; exact Sz
    exact_mod_cast this
  refine ⟨hxB, Sz, areaZ, ?_, ?_⟩
  · by_contra! h0
    have z : a.natAbs = 0 := by omega
    simp [area, z] at pos
  · intro e
    simp [area, gap, e] at pos

private theorem reduced {N D : ℕ} (co : N.Coprime D) (hd : 0 < D) :
    ((N:ℚ)/D).num = N ∧ ((N:ℚ)/D).den = D := by
  have hd' : (0:ℤ) < D := by exact_mod_cast hd
  have co' : Nat.Coprime (N:ℤ).natAbs (D:ℤ).natAbs := by simpa using co
  have h1 := Rat.num_div_eq_of_coprime hd' co'
  have h2 := Rat.den_div_eq_of_coprime hd' co'
  push_cast at h1 h2
  exact ⟨h1, by exact_mod_cast h2⟩

/-- One doubling step, for either sign of x. -/
theorem double_step {n : ℕ} (hn : 0 < n) {x y : ℚ} (h : (curve (-(n:ℚ)^2)).Nonsingular x y)
    (hy : y ≠ 0) :
    ∃ x' y' h', Point.some x y h + Point.some x y h = Point.some x' y' h' ∧ y' ≠ 0 ∧
      (x'/n).num = (duplicate ((x/n).num.natAbs, (x/n).den)).1 ∧
      (x'/n).den = (duplicate ((x/n).num.natAbs, (x/n).den)).2 := by
  obtain ⟨x', y', h', hP, D⟩ := double_some h hy
  have E := eqn h
  have co := (x/(n:ℚ)).reduced
  have hb := (x/(n:ℚ)).den_pos
  obtain ⟨hxB, Sz, areaZ, ha, hne⟩ := start hn E hy hb (Rat.num_div_den _)
  set a := (x/(n:ℚ)).num
  set b := (x/(n:ℚ)).den
  have nq : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have Sq : (0:ℚ) < a*b*(a^2-b^2) := by exact_mod_cast Sz
  -- the abscissa of the double before cancellation
  have key : (n:ℚ)^3*(4*(a*b*(a^2-b^2))*x'-n*(a^2+b^2)^2) = 0 := by
    linear_combination (-4*x'*(b:ℚ)^4)*E - (b:ℚ)^4*D +
      ((x*b+n*a)*((x*b)^2+(n*a)^2+2*n^2*b^2) -
        4*x'*b*((x*b)^2+x*b*(n*a)+(n*a)^2-n^2*b^2))*hxB
  have key' : 4*(a*b*(a^2-b^2))*x' = n*(a^2+b^2)^2 := by
    have := (mul_eq_zero.mp key).resolve_left (pow_ne_zero 3 nq)
    linear_combination this
  have numQ : ((numerator a.natAbs b : ℕ) : ℚ) = ((a:ℚ)^2+(b:ℚ)^2)^2 := by
    have : ((numerator a.natAbs b : ℕ) : ℤ) = (a^2+(b:ℤ)^2)^2 := by
      unfold numerator
      simp only [Nat.cast_pow, Nat.cast_add, Int.natAbs_pow_two]
    exact_mod_cast this
  have denQ : ((denominator a.natAbs b : ℕ) : ℚ) = 4*(a*b*(a^2-b^2)) := by
    have : ((denominator a.natAbs b : ℕ) : ℤ) = 4*(a*(b:ℤ)*(a^2-(b:ℤ)^2)) := by
      unfold denominator
      push_cast
      rw [areaZ]
    exact_mod_cast this
  have d4 : (4:ℚ)*(a*b*(a^2-b^2)) ≠ 0 := (mul_pos (by norm_num : (0:ℚ) < 4) Sq).ne'
  have raw : x'/n = (numerator a.natAbs b : ℚ)/(denominator a.natAbs b : ℚ) := by
    rw [numQ, denQ, div_eq_div_iff nq d4]
    linear_combination key'
  -- exact cancellation gives the reduced state
  obtain ⟨cz, dz, lt, -, -⟩ := duplicate_state co ha hb hne
  set z := duplicate (a.natAbs, b)
  have g := duplication_gcd co
  have c2 : 0 < (cancellation a.natAbs b)^2 := pow_pos (cancellation_pos _ _) _
  have dn : (cancellation a.natAbs b)^2 ∣ numerator a.natAbs b := by
    rw [← g]; exact Nat.gcd_dvd_left _ _
  have dd : (cancellation a.natAbs b)^2 ∣ denominator a.natAbs b := by
    rw [← g]; exact Nat.gcd_dvd_right _ _
  have z1 : z.1 * (cancellation a.natAbs b)^2 = numerator a.natAbs b := Nat.div_mul_cancel dn
  have z2 : z.2 * (cancellation a.natAbs b)^2 = denominator a.natAbs b := Nat.div_mul_cancel dd
  have hx' : x'/n = (z.1:ℚ)/z.2 := by
    rw [raw, ← z1, ← z2, Nat.cast_mul, Nat.cast_mul]
    exact mul_div_mul_right _ _ (by exact_mod_cast c2.ne')
  obtain ⟨rn, rd⟩ := reduced cz dz
  refine ⟨x', y', h', hP, ?_, by rw [hx']; exact rn, by rw [hx']; exact rd⟩
  -- 2P lies beyond x = n, so its ordinate is nonzero
  have n0 : (0:ℚ) < n := by exact_mod_cast hn
  have dzq : (0:ℚ) < z.2 := by exact_mod_cast dz
  have gt : (1:ℚ) < x'/n := by
    rw [hx', one_lt_div dzq]
    exact_mod_cast lt
  have nx : (n:ℚ) < x' := (one_lt_div n0).mp gt
  intro y0
  have E' := eqn h'
  rw [y0] at E'
  have : (0:ℚ) < x'*(x'^2-(n:ℚ)^2) :=
    mul_pos (by linarith) (by nlinarith [mul_pos (sub_pos.mpr nx) (by linarith : (0:ℚ) < x'+n)])
  linarith

/-- The bridge: for j ≥ 0 the point 2^(j+1) P is finite with nonzero
ordinate, and its reduced normalized abscissa is the (j+1)-st iterate. -/
theorem double_orbit {n : ℕ} (hn : 0 < n) {x y : ℚ} (h : (curve (-(n:ℚ)^2)).Nonsingular x y)
    (hy : y ≠ 0) (j : ℕ) :
    ∃ x' y' h', (2^(j+1) : ℕ) • Point.some x y h = Point.some x' y' h' ∧ y' ≠ 0 ∧
      (x'/n).num = ((duplicate^[j+1]) ((x/n).num.natAbs, (x/n).den)).1 ∧
      (x'/n).den = ((duplicate^[j+1]) ((x/n).num.natAbs, (x/n).den)).2 := by
  induction j with
  | zero =>
    obtain ⟨x', y', h', hP, hy', hnum, hden⟩ := double_step hn h hy
    exact ⟨x', y', h', by rw [zero_add, pow_one, two_nsmul]; exact hP, hy', hnum, hden⟩
  | succ j ih =>
    obtain ⟨x₁, y₁, h₁, hP, hy₁, hnum, hden⟩ := ih
    obtain ⟨x', y', h', hQ, hy', hnum', hden'⟩ := double_step hn h₁ hy₁
    have state : ((x₁/n).num.natAbs, (x₁/n).den) =
        (duplicate^[j+1]) ((x/n).num.natAbs, (x/n).den) := by
      rw [hnum, hden, Int.natAbs_natCast]
    have next : (duplicate^[j+1+1]) ((x/n).num.natAbs, (x/n).den) =
        duplicate ((x₁/n).num.natAbs, (x₁/n).den) := by
      rw [state, Function.iterate_succ_apply']
    have smul : (2^(j+1+1) : ℕ) • Point.some x y h =
        Point.some x₁ y₁ h₁ + Point.some x₁ y₁ h₁ := by
      -- `pow_succ` under the point `•` times out; rewrite the exponent in ℕ
      have e : (2^(j+1+1) : ℕ) = 2^(j+1) + 2^(j+1) := by ring
      rw [e, add_nsmul, hP]
    rw [next]
    exact ⟨x', y', h', smul.trans hQ, hy', hnum', hden'⟩

/-- x/n at a finite point, and 0 at infinity. -/
def normalizedX (n : ℕ) : (curve (-(n:ℚ)^2)).Point → ℚ
  | .zero => 0
  | .some x _ _ => x/n

/-- `lowerLog` of the starting pair is the normalized log numerator of the
abscissae x(2^(j+1) P)/n of the group orbit. -/
theorem lowerLog_eq_orbit {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (h : (curve (-(n:ℚ)^2)).Nonsingular x y) (hy : y ≠ 0) :
    lowerLog (x/n).num.natAbs (x/n).den = fun j =>
      Real.log ((normalizedX n ((2^(j+1) : ℕ) • Point.some x y h)).num : ℝ) / (4:ℝ)^(j+1) := by
  funext j
  obtain ⟨x', y', h', hP, -, hnum, -⟩ := double_orbit hn h hy j
  simp only [lowerLog, hP, normalizedX, hnum, Int.cast_natCast]

/-- The normalized log numerators of x(2^(j+1) P)/n converge, and the
certified intervals of `height_limit_intervals` contain the limit. -/
theorem orbit_height_limit {n : ℕ} (hn : 0 < n) {x y : ℚ}
    (h : (curve (-(n:ℚ)^2)).Nonsingular x y) (hy : y ≠ 0) :
    ∃ H : ℝ, Tendsto (fun j : ℕ =>
        Real.log ((normalizedX n ((2^(j+1) : ℕ) • Point.some x y h)).num : ℝ) / (4:ℝ)^(j+1))
      atTop (𝓝 H) ∧
      ∀ j, lowerLog (x/n).num.natAbs (x/n).den j ≤ H ∧
        H ≤ upperLog (x/n).num.natAbs (x/n).den j := by
  obtain ⟨-, -, -, ha, hne⟩ := start hn (eqn h) hy (x/(n:ℚ)).den_pos (Rat.num_div_den _)
  obtain ⟨H, lim, bounds⟩ :=
    height_limit_intervals (x/(n:ℚ)).reduced ha (x/(n:ℚ)).den_pos hne
  rw [lowerLog_eq_orbit hn h hy] at lim
  exact ⟨H, lim, fun j => ⟨(bounds j).1, (bounds j).2.1⟩⟩

#print axioms nonsingular_of_curve
#print axioms double_step
#print axioms double_orbit
#print axioms lowerLog_eq_orbit
#print axioms orbit_height_limit

end AxisRankHeightOrbit
