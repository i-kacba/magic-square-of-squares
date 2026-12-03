import MagicSquareResearch.AxisRankHeightFloor
import MagicSquareResearch.AxisRankHeightOrbit

/-! Discharge the triangle-area input using a rational point on the
squarefree congruent-number model, including its bounded real component. -/
namespace AxisRankDuplication

open Filter
open scoped Topology

theorem area_of_rational_point {n : ℕ} (sf : Squarefree n) {x y : ℚ}
    (hy : y ≠ 0) (curve : y^2=x^3-(n:ℚ)^2*x) :
    let q := x/(n:ℚ)
    ∃ s : ℕ, 0 < s ∧ area q.num.natAbs q.den = n*s^2 := by
  let q := x/(n:ℚ)
  let A := q.num
  let B := q.den
  let V : ℤ := A*(B:ℤ)*(A^2-(B:ℤ)^2)
  have hn : (n:ℚ) ≠ 0 := by exact_mod_cast sf.ne_zero
  have hb : (B:ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hx : x = (n:ℚ)*(A:ℚ)/(B:ℚ) := by
    have H := q.num_div_den
    change (A:ℚ)/(B:ℚ)=x/(n:ℚ) at H
    field_simp [hn,hb] at H ⊢
    linarith
  have rat : (((n:ℤ)*V:ℤ) : ℚ) = (y*(B:ℚ)^2/n)^2 := by
    dsimp only [V]
    push_cast
    calc
      _ = ((n*(A:ℚ)/B)^3-(n:ℚ)^2*(n*(A:ℚ)/B))*(B:ℚ)^4/n^2 := by
        field_simp [hn,hb]
      _ = y^2*(B:ℚ)^4/n^2 := by rw [←hx, ←curve]
      _ = _ := by ring
  have hsquare : IsSquare ((n:ℤ)*V) := Rat.isSquare_intCast_iff.mp
    ⟨_, by simpa only [pow_two] using rat⟩
  obtain ⟨t, ht⟩ := hsquare
  have htNat := congrArg Int.natAbs ht
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at htNat
  have natSquare : n*V.natAbs = t.natAbs^2 := by simpa [sq] using htNat
  have ndvd := (sf.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (show n ∣ t.natAbs^2 by rw [←natSquare]; exact dvd_mul_right _ _)
  obtain ⟨s, hs⟩ := ndvd
  have areaEq : area A.natAbs B = n*s^2 := by
    rw [area_eq_natAbs]
    change V.natAbs=n*s^2
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero sf.ne_zero)
    rw [natSquare, hs]
    ring
  have nV : (n:ℤ)*V ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at rat
    exact (pow_ne_zero 2 (div_ne_zero (mul_ne_zero hy (pow_ne_zero 2 hb)) hn)) rat.symm
  have st : 0 < s := by
    by_contra! h
    have hz : s=0 := by omega
    rw [hz] at hs
    have ht0 : t=0 := Int.natAbs_eq_zero.mp (by simpa using hs)
    exact nV (by simpa [ht0] using ht)
  exact ⟨s, st, areaEq⟩

theorem height_lower_of_rational_point {n : ℕ} (sf : Squarefree n) {x y : ℚ}
    (hy : y ≠ 0) (curve : y^2=x^3-(n:ℚ)^2*x) :
    let q := x/(n:ℚ)
    ∃ H : ℝ, Tendsto (lowerLog q.num.natAbs q.den) atTop (𝓝 H) ∧
      Real.log (heightRadicand n : ℝ) / 8 ≤ H := by
  let q := x/(n:ℚ)
  obtain ⟨s, hs, eq⟩ := area_of_rational_point sf hy curve
  change area q.num.natAbs q.den = n*s^2 at eq
  have pos : 0 < area q.num.natAbs q.den := eq ▸ Nat.mul_pos
    (Nat.pos_of_ne_zero sf.ne_zero) (pow_pos hs _)
  have ha : 0 < q.num.natAbs := by
    by_contra! h
    have z : q.num.natAbs = 0 := by omega
    simp [area, z] at pos
  have hn : q.num.natAbs ≠ q.den := by
    intro h
    simp [area, gap, h] at pos
  exact height_lower_of_area q.reduced ha q.den_pos hn sf hs eq

/-- The lower bound for the actual group orbit with the canonical-height
normalization. H is the limit of one half the normalized abscissa height. -/
theorem canonical_height_lower {n : ℕ} (sf : Squarefree n) {x y : ℚ}
    (hy : y ≠ 0) (curve : y^2=x^3-(n:ℚ)^2*x) :
    let pt := WeierstrassCurve.Affine.Point.some x y
      (AxisRankHeightOrbit.nonsingular_of_curve (Nat.pos_of_ne_zero sf.ne_zero) curve)
    ∃ H : ℝ, Tendsto (fun j : ℕ =>
      (Real.log ((AxisRankHeightOrbit.normalizedX n ((2^(j+1) : ℕ) • pt)).num : ℝ) /
        (4:ℝ)^(j+1)) / 2) atTop (𝓝 H) ∧ Real.log (heightRadicand n : ℝ) / 16 ≤ H := by
  let hn := Nat.pos_of_ne_zero sf.ne_zero
  have hp := AxisRankHeightOrbit.nonsingular_of_curve hn curve
  obtain ⟨H, lim, lb⟩ := height_lower_of_rational_point sf hy curve
  rw [AxisRankHeightOrbit.lowerLog_eq_orbit hn hp hy] at lim
  exact ⟨H/2, lim.div_const 2, by linarith⟩

#print axioms canonical_height_lower
#print axioms area_of_rational_point
#print axioms height_lower_of_rational_point
end AxisRankDuplication

