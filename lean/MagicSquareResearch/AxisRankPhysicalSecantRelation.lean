import MagicSquareResearch.AxisRankPhysicalSecantAdditive

/-! The zero-sum coefficient constraint on an integral physical axis. -/

namespace MagicSquareAxisRankPhysicalSecant

open MagicSquareAxisRankProgression (E)

variable {p s : ℕ} [Fact p.Prime]

/-- An oriented physical endpoint difference belongs to the depth of its offset,
and its parameter agrees with `u/(2y₀)` to twice that depth. -/
theorem physical_difference_depth (hp : 2 < p) (hs : 0 < s) {D m u y y₀ : ℤ}
    (hD : D ≠ 0) (hu : u ≠ 0) (hpow : (p : ℤ)^s ∣ u)
    (hy₀p : ¬ (p : ℤ) ∣ y₀) (hori : (p : ℤ) ∣ y-y₀)
    (hy : y^2=(m+u)^3-D^2*(m+u)) (hy₀ : y₀^2=m^3-D^2*m) :
    let Q := intPoint hD hy - intPoint hD hy₀
    HasDepth p s Q ∧ Small p (2*s) (2*(y₀ : ℚ)*parameter Q-u) := by
  let Q := intPoint hD hy - intPoint hD hy₀
  let A := secantA m u y y₀
  let B := secantB m u y y₀
  have hpu := (dvd_pow_self (p : ℤ) hs.ne').trans hpow
  have unit : UnitLift p (B : ℚ) := UnitLift.of_int (secant_denominator_unit hp hpu hy₀p hori)
  have hB := unit.ne_zero
  have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu
  have ht := parameter_difference hD hu hy hy₀ (show B ≠ 0 by exact_mod_cast hB)
  change parameter Q = (u : ℚ)*A/B at ht
  have hw : chartW Q = (u : ℚ)^3/B := by
    obtain ⟨_, he⟩ := physical_difference hD hu hy hy₀
    change chartW (intPoint hD hy - intPoint hD hy₀) = _
    rw [he, chartW]
    change (-1 : ℚ)/(-(B : ℚ)/(u : ℚ)^3) = (u : ℚ)^3/B
    field_simp [huq, hB]
  have huSmall := (Small.int_iff s u).mpr hpow
  change HasDepth p s Q ∧ Small p (2*s) (2*(y₀ : ℚ)*parameter Q-u)
  refine ⟨⟨Or.inr (by rw [hw]; exact div_ne_zero (pow_ne_zero _ huq) hB), ?_, ?_⟩, ?_⟩
  · rw [ht]
    simpa using (huSmall.mul (Small.int (p := p) A)).div_unit unit
  · rw [hw]
    simpa only [Nat.mul_comm s 3] using (huSmall.pow 3).div_unit unit
  · have hc := (Small.int_iff (2*s) (2*y₀*(u*A)-u*B)).mpr
      (first_digit_congruence hp hy₀p hori hpow hy hy₀)
    have eq : 2*(y₀ : ℚ)*parameter Q-u = ((2*y₀*(u*A)-u*B : ℤ) : ℚ)/B := by
      rw [ht]
      push_cast
      field_simp [hB]
    rw [eq]
    exact hc.div_unit unit

/-- The endpoint parameter residue, after multiplying by `2y₀`. -/
theorem physical_parameterMod (hp : 2 < p) (hs : 0 < s) {D m u y y₀ : ℤ}
    (hD : D ≠ 0) (hu : u ≠ 0) (hpow : (p : ℤ)^s ∣ u)
    (hy₀p : ¬ (p : ℤ) ∣ y₀) (hori : (p : ℤ) ∣ y-y₀)
    (hy : y^2=(m+u)^3-D^2*(m+u)) (hy₀ : y₀^2=m^3-D^2*m) :
    let Q : depthSubgroup p s hs D := ⟨_, (physical_difference_depth hp hs hD hu hpow hy₀p hori hy hy₀).1⟩
    ((2*y₀ : ℤ) : ZMod (p^(2*s)))*parameterMod hs D Q = (u : ZMod (p^(2*s))) := by
  intro Q
  let z : ℤ_[p] := ((2*y₀ : ℤ) : ℤ_[p])*parameterLift Q - (u : ℤ_[p])
  have hz : (z : ℚ_[p]) = ((2*(y₀ : ℚ)*parameter (Q : (E (D : ℚ)).Point)-u : ℚ) : ℚ_[p]) := by
    have htwo : ((2*y₀ : ℤ) : ℚ) = 2*(y₀ : ℚ) := by
      rw [two_mul, Int.cast_add, two_mul]
    rw [← htwo]
    simp only [z, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_intCast, coe_parameterLift,
      Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast]
  have hc := (Small.of_lift hz).mp (physical_difference_depth hp hs hD hu hpow hy₀p hori hy hy₀).2
  have h0 := (toZModPow_eq_zero_iff z).mpr hc
  apply sub_eq_zero.mp
  change ((2*y₀ : ℤ) : ZMod (p^(2*s))) * PadicInt.toZModPow (2*s) (parameterLift Q) -
    (u : ZMod (p^(2*s))) = 0
  simpa only [z, map_sub, map_mul, map_intCast] using h0

private theorem coprime_prime_of_not_dvd {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) :
    IsCoprime (p : ℤ) x := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast,
    (Fact.out : p.Prime).coprime_iff_not_dvd, ← Int.natCast_dvd]
  exact hx

/-- A zero-sum relation among the three oriented physical points forces the
endpoint coefficients to agree modulo the full prime power in the step. -/
theorem endpoint_coefficient_difference_dvd (hp : 2 < p) (hs : 0 < s)
    {D m S ym yp y₀ k : ℤ} (hD : D ≠ 0) (hS : S ≠ 0) (hstep : S = (p : ℤ)^s*k)
    (hk : ¬ (p : ℤ) ∣ k) (hy₀p : ¬ (p : ℤ) ∣ y₀)
    (hm : (p : ℤ) ∣ ym-y₀) (hpp : (p : ℤ) ∣ yp-y₀)
    (hym : ym^2=(m+(-S))^3-D^2*(m+(-S))) (hyp : yp^2=(m+S)^3-D^2*(m+S))
    (hy₀ : y₀^2=m^3-D^2*m) {a b c : ℤ} (hzero : a+b+c = 0)
    (hrel : a • intPoint hD hym + b • intPoint hD hy₀ + c • intPoint hD hyp = 0) :
    (p : ℤ)^s ∣ c-a := by
  have hpos : (p : ℤ)^s ∣ S := ⟨k, hstep⟩
  have hneg : (p : ℤ)^s ∣ -S := Int.dvd_neg.mpr hpos
  let P₀ := intPoint hD hy₀
  let P₁ := intPoint hD hym
  let P₂ := intPoint hD hyp
  let H := depthSubgroup p s hs D
  change a • P₁+b • P₀+c • P₂ = 0 at hrel
  let U : H := ⟨P₁-P₀, (physical_difference_depth hp hs hD (neg_ne_zero.mpr hS) hneg hy₀p hm hym hy₀).1⟩
  let V : H := ⟨P₂-P₀, (physical_difference_depth hp hs hD hS hpos hy₀p hpp hyp hy₀).1⟩
  have split : a • U+c • V = 0 := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, ZeroMemClass.coe_zero]
    change a • (P₁-P₀)+c • (P₂-P₀) = 0
    calc
      _ = a • P₁+b • P₀+c • P₂ - (a+b+c) • P₀ := by
        simp only [zsmul_sub, add_zsmul]
        abel
      _ = 0 := by simp [hrel, hzero]
  let F := ZMod (p^(2*s))
  let f := parameterMod (p := p) hs D
  have Hsum : (a : F)*f U+(c : F)*f V = 0 := by
    simpa only [map_add, map_zsmul, map_zero, zsmul_eq_mul] using congrArg f split
  have HU : (2*(y₀ : F))*f U = -(S : F) := by
    simpa [U, f] using physical_parameterMod hp hs hD (neg_ne_zero.mpr hS) hneg hy₀p hm hym hy₀
  have HV : (2*(y₀ : F))*f V = (S : F) := by
    simpa [V, f] using physical_parameterMod hp hs hD hS hpos hy₀p hpp hyp hy₀
  have hcast : (((c-a)*S : ℤ) : F) = 0 := by
    change (((c-a)*S : ℤ) : ZMod (p^(2*s))) = 0
    rw [Int.cast_mul, Int.cast_sub]
    linear_combination (2*(y₀ : F))*Hsum - (a : F)*HU - (c : F)*HV
  have hdiv : (p : ℤ)^(2*s) ∣ (c-a)*S := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((c-a)*S) (p^(2*s))).mp hcast
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hcancel : (p : ℤ)^s ∣ (c-a)*k := by
    rw [hstep, two_mul, pow_add] at hdiv
    apply (mul_dvd_mul_iff_left (pow_ne_zero s hp0)).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hdiv
  exact (coprime_prime_of_not_dvd hk).pow_left.dvd_of_dvd_mul_right hcancel

/-- The same constraint holds if a prime-to-`p` multiplier kills the affine
relation, as when lifting a relation modulo prime-to-`p` torsion. -/
theorem endpoint_coefficient_difference_dvd_of_killed (hp : 2 < p) (hs : 0 < s)
    {D m S ym yp y₀ k : ℤ} (hD : D ≠ 0) (hS : S ≠ 0) (hstep : S = (p : ℤ)^s*k)
    (hk : ¬ (p : ℤ) ∣ k) (hy₀p : ¬ (p : ℤ) ∣ y₀)
    (hm : (p : ℤ) ∣ ym-y₀) (hpp : (p : ℤ) ∣ yp-y₀)
    (hym : ym^2=(m+(-S))^3-D^2*(m+(-S))) (hyp : yp^2=(m+S)^3-D^2*(m+S))
    (hy₀ : y₀^2=m^3-D^2*m) {a b c n : ℤ} (hzero : a+b+c = 0)
    (hn : ¬ (p : ℤ) ∣ n)
    (hkill : n • (a • intPoint hD hym + b • intPoint hD hy₀ + c • intPoint hD hyp) = 0) :
    (p : ℤ)^s ∣ c-a := by
  have hsum : n*a+n*b+n*c = 0 := by rw [← mul_add, ← mul_add, hzero, mul_zero]
  have hrel : (n*a) • intPoint hD hym + (n*b) • intPoint hD hy₀ +
      (n*c) • intPoint hD hyp = 0 := by
    simpa only [zsmul_add, mul_smul] using hkill
  have hdvd := endpoint_coefficient_difference_dvd hp hs hD hS hstep hk hy₀p
    hm hpp hym hyp hy₀ hsum hrel
  apply (coprime_prime_of_not_dvd hn).pow_left.dvd_of_dvd_mul_left
  simpa only [mul_sub] using hdvd

#print axioms physical_difference_depth
#print axioms physical_parameterMod
#print axioms endpoint_coefficient_difference_dvd
#print axioms endpoint_coefficient_difference_dvd_of_killed

end MagicSquareAxisRankPhysicalSecant
