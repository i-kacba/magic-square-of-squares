import MagicSquareResearch.AxisRankPhysicalSecantFullDepth

/-! The dyadic normalization of the physical secants. -/

namespace MagicSquareAxisRankPhysicalSecant

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Odd ordinates can be oriented to agree modulo four. -/
theorem orient_ordinate_mod_four {y y₀ : ℤ} (hy : ¬ (2 : ℤ) ∣ y) (hy₀ : ¬ (2 : ℤ) ∣ y₀) :
    ∃ z : ℤ, (z = y ∨ z = -y) ∧ (4 : ℤ) ∣ z-y₀ := by
  by_cases h : (4 : ℤ) ∣ y-y₀
  · exact ⟨y, Or.inl rfl, h⟩
  · exact ⟨-y, Or.inr rfl, by omega⟩

/-- With orientation modulo four the dyadic secant has the depth of `u/2`. -/
theorem physical_dyadic_difference_depth {r : ℕ} (hr : 0 < r) {D m u y y₀ : ℤ}
    (hD : D ≠ 0) (hu : u ≠ 0) (hpow : (2 : ℤ)^(r+1) ∣ u)
    (hy₀p : ¬ (2 : ℤ) ∣ y₀) (hori : (4 : ℤ) ∣ y-y₀)
    (hy : y^2=(m+u)^3-D^2*(m+u)) (hy₀ : y₀^2=m^3-D^2*m) :
    HasDepth 2 r (intPoint hD hy - intPoint hD hy₀) := by
  obtain ⟨k, hk⟩ := hpow
  obtain ⟨j, hj⟩ := hori
  let v : ℤ := 2^r*k
  let L : ℤ := y₀+2*j
  have huv : u = 2*v := by dsimp [v]; rw [hk, pow_succ']; ring
  have hl : y+y₀ = 2*L := by dsimp [L]; linear_combination hj
  have hL : ¬ (2 : ℤ) ∣ L := by
    intro h
    apply hy₀p
    exact (show L-2*j = y₀ by dsimp [L]; ring) ▸ dvd_sub h (dvd_mul_right _ _)
  have hv : (2 : ℤ)^r ∣ v := ⟨k, rfl⟩
  have hv₂ := (dvd_pow_self (2 : ℤ) hr.ne').trans hv
  let A := L^2-(m+u+m)*v^2
  let B := L*(L^2-(2*(m+u)+m)*v^2)+y*v^3
  have hA : secantA m u y y₀ = 4*A := by
    dsimp [secantA, A]
    rw [hl, huv]
    ring
  have hB : secantB m u y y₀ = 8*B := by
    dsimp [secantB, B]
    rw [hl, huv]
    ring
  have hv0 := (ZMod.intCast_zmod_eq_zero_iff_dvd v 2).mpr hv₂
  have hL0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd L 2).mp hL
  have hB0 : (B : ZMod 2) ≠ 0 := by
    have hb : (B : ZMod 2) = (L : ZMod 2)^3 := by simp [B, hv0, pow_succ, mul_assoc]
    rw [hb]
    exact pow_ne_zero 3 hL0
  have unit := UnitLift.of_int (mt (ZMod.intCast_zmod_eq_zero_iff_dvd B 2).mpr hB0)
  have hBq := unit.ne_zero
  have hb : secantB m u y y₀ ≠ 0 := by
    rw [hB]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hBq)
  have hvq : (v : ℚ) ≠ 0 := by
    intro h
    have hz : v = 0 := by exact_mod_cast h
    exact hu (by simp [huv, hz])
  let Q := intPoint hD hy - intPoint hD hy₀
  have ht : parameter Q = (v : ℚ)*A/B := by
    change parameter (intPoint hD hy - intPoint hD hy₀) = _
    rw [parameter_difference hD hu hy hy₀ hb, hA, hB, huv]
    push_cast
    field_simp [hBq]
    ring
  have hw : chartW Q = (v : ℚ)^3/B := by
    obtain ⟨_, he⟩ := physical_difference hD hu hy hy₀
    change chartW (intPoint hD hy - intPoint hD hy₀) = _
    rw [he, chartW, hB, huv]
    push_cast
    field_simp [hvq, hBq]
    ring
  have hsmall := (Small.int_iff (p := 2) r v).mpr hv
  change HasDepth 2 r Q
  refine ⟨Or.inr (by rw [hw]; exact div_ne_zero (pow_ne_zero _ hvq) hBq), ?_, ?_⟩
  · rw [ht]
    simpa using (hsmall.mul (Small.int (p := 2) A)).div_unit unit
  · rw [hw]
    simpa only [Nat.mul_comm r 3] using (hsmall.pow 3).div_unit unit

/-- At a common dyadic prime the oriented relation has `2^(s-1) ∣ C`. -/
theorem full_dyadic_coefficient_sum_dvd {s : ℕ} (hs : 0 < s)
    {D m S ym yp y₀ : ℤ} (hD : D ≠ 0) (hS : S ≠ 0) (hpD : (2 : ℤ) ∣ D)
    (hpS : (2 : ℤ)^s ∣ S) (hmu : ¬ (2 : ℤ) ∣ m)
    (hm : (4 : ℤ) ∣ ym-y₀) (hpp : (4 : ℤ) ∣ yp-y₀)
    (hym : ym^2=(m+(-S))^3-D^2*(m+(-S))) (hyp : yp^2=(m+S)^3-D^2*(m+S))
    (hy₀ : y₀^2=m^3-D^2*m) {a b c : ℤ}
    (hrel : a • intPoint hD hym + b • intPoint hD hy₀ + c • intPoint hD hyp = 0) :
    (2 : ℤ)^(s-1) ∣ a+b+c := by
  by_cases h : s = 1
  · simp [h]
  have hr : 0 < s-1 := by omega
  have hpos : (2 : ℤ)^((s-1)+1) ∣ S := by
    rwa [show (s-1)+1 = s by omega]
  obtain ⟨hyu, hP₀⟩ := physical_exact_cusp_depth hD hpD hmu hy₀
  have Hm := physical_dyadic_difference_depth hr hD (neg_ne_zero.mpr hS) (Int.dvd_neg.mpr hpos)
    hyu hm hym hy₀
  have Hp := physical_dyadic_difference_depth hr hD hS hpos hyu hpp hyp hy₀
  exact pow_dvd_of_cusp_smul_depth (pow_dvd_pow_of_dvd hpD 2) hP₀
    (depth_of_coefficient_sum hr Hm Hp hrel)

#print axioms orient_ordinate_mod_four
#print axioms physical_dyadic_difference_depth
#print axioms full_dyadic_coefficient_sum_dvd

end MagicSquareAxisRankPhysicalSecant
