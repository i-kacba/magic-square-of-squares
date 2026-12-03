import MagicSquareResearch.AxisRankPhysicalSecantCusp
import MagicSquareResearch.AxisRankPhysicalSecantRelation

/-! Exact multiplication steps in the physical curve's filtration at infinity. -/

namespace MagicSquareAxisRankPhysicalSecant

open MagicSquareAxisRankProgression (E)

variable {p : ℕ} [Fact p.Prime]

local notation "t" => parameter

private theorem depth_weaken {D : ℚ} {m n : ℕ} {P : (E D).Point}
    (h : HasDepth p n P) (hmn : m ≤ n) : HasDepth p m P :=
  ⟨h.1, h.2.1.weaken hmn, h.2.2.weaken (Nat.mul_le_mul_left 3 hmn)⟩

/-- A point lies at depth `d` and its parameter has a nonzero digit there. -/
def HasExactDepth (p : ℕ) [Fact p.Prime] (d : ℕ) {D : ℚ} (P : (E D).Point) : Prop :=
  HasDepth p d P ∧ ¬ Small p (d+1) (t P)

private theorem small_prime_mul_iff {d : ℕ} {x : ℚ} :
    Small p (d+1) ((p : ℚ)*x) ↔ Small p d x := by
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [Rat.cast_mul, Rat.cast_natCast, pow_succ', mul_assoc] at hz
    exact mul_left_cancel₀ hp0 hz
  · rintro ⟨z, hz⟩
    exact ⟨z, by rw [Rat.cast_mul, Rat.cast_natCast, hz, pow_succ', mul_assoc]⟩

private theorem dvd_of_small_mul {d : ℕ} {x : ℚ} {C : ℤ}
    (hx : ¬ Small p d x) (h : Small p d ((C : ℚ)*x)) : (p : ℤ) ∣ C := by
  by_contra hn
  have unit := UnitLift.of_int hn
  have hh := h.div_unit unit
  rw [mul_div_cancel_left₀ x unit.ne_zero] at hh
  exact hx hh

private theorem zsmul_error {D : ℤ} {n : ℕ} (H : AddSubgroup (E (D : ℚ)).Point)
    (hadd : ∀ {P Q : (E (D : ℚ)).Point}, P ∈ H → Q ∈ H →
      Small p n (t (P+Q)-(t P+t Q)))
    {P : (E (D : ℚ)).Point} (hP : P ∈ H) (C : ℤ) :
    Small p n (t (C • P)-(C : ℚ)*t P) := by
  have nat (k : ℕ) : Small p n (t (k • P)-(k : ℚ)*t P) := by
    induction k with
    | zero =>
      simp only [zero_nsmul, Nat.cast_zero, zero_mul, sub_zero]
      exact Small.zero _
    | succ k ih =>
      rw [succ_nsmul, Nat.cast_succ]
      have eq : t (k • P+P)-((k : ℚ)+1)*t P =
          (t (k • P+P)-(t (k • P)+t P))+(t (k • P)-(k : ℚ)*t P) := by ring
      rw [eq]
      exact (hadd (H.nsmul_mem hP k) hP).add ih
  cases C with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, natCast_zsmul, Int.cast_natCast] using nat k
  | negSucc k =>
    rw [Int.negSucc_eq, ← Int.natCast_succ, neg_zsmul, (chart_neg _).1, Int.cast_neg,
      natCast_zsmul, Int.cast_natCast]
    simpa only [neg_mul, neg_sub_neg, neg_sub] using (nat (k+1)).neg

private theorem exact_depth_of_prime_error {d : ℕ} {D : ℤ} {P Q : (E (D : ℚ)).Point}
    (hP : HasExactDepth p d P) (hQ : HasDepth p 0 Q)
    (he : Small p (d+2) (t Q-(p : ℚ)*t P)) : HasExactDepth p (d+1) Q := by
  have hx := small_prime_mul_iff.mpr hP.1.2.1
  have ht := (he.weaken (by omega : d+1 ≤ d+2)).add hx
  rw [sub_add_cancel] at ht
  refine ⟨hasDepth_of_integral_w (by omega) hQ.1 ht hQ.2.2, ?_⟩
  intro hh
  have h := hh.sub he
  rw [sub_sub_cancel] at h
  exact hP.2 (small_prime_mul_iff.mp h)

/-- Multiplication by `p` raises every positive exact depth by one. -/
theorem exact_depth_prime_smul {d : ℕ} (hd : 0 < d) {D : ℤ} {P : (E (D : ℚ)).Point}
    (hP : HasExactDepth p d P) : HasExactDepth p (d+1) ((p : ℤ) • P) := by
  let H := depthSubgroup p d hd D
  have hmem : P ∈ H := hP.1
  have hQ : HasDepth p d ((p : ℤ) • P) := H.zsmul_mem hmem (p : ℤ)
  have he := zsmul_error H (fun h₁ h₂ => (depth_add hd h₁ h₂).2) hmem (p : ℤ)
  apply exact_depth_of_prime_error hP (depth_weaken hQ (Nat.zero_le _))
  simpa only [Int.cast_natCast] using he.weaken (by omega : d+2 ≤ 5*d)

/-- At the integral cusp, a unit parameter lands at exact depth one after
multiplication by `p` as soon as the cusp congruence holds modulo `p²`. -/
theorem cusp_exact_depth_prime_smul {D : ℤ} (hD : (p : ℤ)^2 ∣ D^2)
    {P : (E (D : ℚ)).Point} (hP : HasExactDepth p 0 P) : HasExactDepth p 1 ((p : ℤ) • P) := by
  let H := cuspSubgroup p (by decide : 0 < 2) hD
  have hmem : P ∈ H := hP.1
  have hQ : HasDepth p 0 ((p : ℤ) • P) := H.zsmul_mem hmem (p : ℤ)
  have he := zsmul_error H (fun h₁ h₂ => (cusp_chart_add (by decide) hD h₁ h₂).2) hmem (p : ℤ)
  apply exact_depth_of_prime_error hP hQ
  simpa only [Int.cast_natCast] using he

/-- If a multiple of an exact-depth point gains `r` levels, its coefficient
is divisible by `p^r`. -/
theorem pow_dvd_of_exact_depth_smul {D : ℤ} (r : ℕ) {d : ℕ} (hd : 0 < d)
    {P : (E (D : ℚ)).Point} (hP : HasExactDepth p d P) {C : ℤ}
    (hQ : HasDepth p (d+r) (C • P)) : (p : ℤ)^r ∣ C := by
  induction r generalizing d P C with
  | zero => simp
  | succ r ih =>
    let H := depthSubgroup p d hd D
    have hmem : P ∈ H := hP.1
    have he := zsmul_error H (fun h₁ h₂ => (depth_add hd h₁ h₂).2) hmem C
    have hv := (hQ.2.1.weaken (show d+1 ≤ d+(r+1) by omega)).sub
      (he.weaken (show d+1 ≤ 5*d by omega))
    rw [sub_sub_cancel] at hv
    obtain ⟨k, rfl⟩ := dvd_of_small_mul hP.2 hv
    have hQ' : HasDepth p ((d+1)+r) (k • ((p : ℤ) • P)) := by
      rw [← mul_smul, mul_comm, show (d+1)+r = d+(r+1) by omega]
      exact hQ
    have hk := ih (by omega : 0 < d+1) (exact_depth_prime_smul hd hP) hQ'
    rw [pow_succ']
    exact mul_dvd_mul_left _ hk

/-- A multiple of a unit cusp point belongs to depth `s` only if its
coefficient is divisible by `p^s`. -/
theorem pow_dvd_of_cusp_smul_depth {D : ℤ} (hD : (p : ℤ)^2 ∣ D^2)
    {P : (E (D : ℚ)).Point} (hP : HasExactDepth p 0 P) {s : ℕ} {C : ℤ}
    (hQ : HasDepth p s (C • P)) : (p : ℤ)^s ∣ C := by
  cases s with
  | zero => simp
  | succ s =>
    let H := cuspSubgroup p (by decide : 0 < 2) hD
    have hmem : P ∈ H := hP.1
    have he := zsmul_error H (fun h₁ h₂ => (cusp_chart_add (by decide) hD h₁ h₂).2) hmem C
    have hv := (hQ.2.1.weaken (show 1 ≤ s+1 by omega)).sub (he.weaken (by decide : 1 ≤ 2))
    rw [sub_sub_cancel] at hv
    obtain ⟨k, rfl⟩ := dvd_of_small_mul hP.2 hv
    have hQ' : HasDepth p (1+s) (k • ((p : ℤ) • P)) := by
      rw [← mul_smul, mul_comm, Nat.add_comm 1 s]
      exact hQ
    have hk := pow_dvd_of_exact_depth_smul s (by decide) (cusp_exact_depth_prime_smul hD hP) hQ'
    rw [pow_succ']
    exact mul_dvd_mul_left _ hk

/-- On the cusp, a finite integral physical point with a unit abscissa has
a unit parameter. -/
theorem physical_exact_cusp_depth {D m y₀ : ℤ} (hD : D ≠ 0) (hpD : (p : ℤ) ∣ D)
    (hm : ¬ (p : ℤ) ∣ m) (hy₀ : y₀^2=m^3-D^2*m) :
    (¬ (p : ℤ) ∣ y₀) ∧ HasExactDepth p 0 (intPoint hD hy₀) := by
  have hD0 := (ZMod.intCast_zmod_eq_zero_iff_dvd D p).mpr hpD
  have hm0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm
  have h := congrArg (fun z : ℤ => (z : ZMod p)) hy₀
  push_cast at h
  rw [hD0, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at h
  have hy : ¬ (p : ℤ) ∣ y₀ := by
    intro hdiv
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd y₀ p).mpr hdiv, zero_pow (by decide : 2 ≠ 0)] at h
    exact (pow_ne_zero 3 hm0) h.symm
  refine ⟨hy, physical_mem_cusp_chart hD hy hy₀, ?_⟩
  intro ht
  have hq : (y₀ : ℚ) ≠ 0 := (UnitLift.of_int hy).ne_zero
  have hparam : (y₀ : ℚ)*t (intPoint hD hy₀) = -(m : ℚ) := by
    change (y₀ : ℚ)*(-(m : ℚ)/(y₀ : ℚ)) = -(m : ℚ)
    field_simp [hq]
  have hh := (Small.int (p := p) y₀).mul ht
  rw [hparam] at hh
  apply hm
  simpa using (Small.int_iff (p := p) 1 m).mp (by simpa using hh.neg)

/-- In a three-point relation, the center times the coefficient sum lies at
the common depth of the two differences. -/
theorem depth_of_coefficient_sum {s : ℕ} (hs : 0 < s) {D : ℤ}
    {P₀ Pm Pp : (E (D : ℚ)).Point} (hm : HasDepth p s (Pm-P₀)) (hpp : HasDepth p s (Pp-P₀))
    {a b c : ℤ} (hrel : a • Pm+b • P₀+c • Pp = 0) : HasDepth p s ((a+b+c) • P₀) := by
  let H := depthSubgroup p s hs D
  have h : a • (Pm-P₀)+c • (Pp-P₀) ∈ H := H.add_mem (H.zsmul_mem hm a) (H.zsmul_mem hpp c)
  have eq : a • (Pm-P₀)+c • (Pp-P₀) = -((a+b+c) • P₀) := by
    calc
      _ = a • Pm+b • P₀+c • Pp - (a+b+c) • P₀ := by
        simp only [zsmul_sub, add_zsmul]
        abel
      _ = _ := by rw [hrel, zero_sub]
  rw [eq] at h
  change (a+b+c) • P₀ ∈ H
  simpa only [neg_neg] using H.neg_mem h

/-- At an odd common prime, the full transverse power divides the sum of
coefficients of the oriented physical relation. -/
theorem full_cusp_coefficient_sum_dvd (hp : 2 < p) {s : ℕ} (hs : 0 < s)
    {D m S ym yp y₀ : ℤ} (hD : D ≠ 0) (hS : S ≠ 0) (hpD : (p : ℤ) ∣ D)
    (hpS : (p : ℤ)^s ∣ S) (hmu : ¬ (p : ℤ) ∣ m)
    (hm : (p : ℤ) ∣ ym-y₀) (hpp : (p : ℤ) ∣ yp-y₀)
    (hym : ym^2=(m+(-S))^3-D^2*(m+(-S))) (hyp : yp^2=(m+S)^3-D^2*(m+S))
    (hy₀ : y₀^2=m^3-D^2*m) {a b c : ℤ}
    (hrel : a • intPoint hD hym + b • intPoint hD hy₀ + c • intPoint hD hyp = 0) :
    (p : ℤ)^s ∣ a+b+c := by
  obtain ⟨hyu, hP₀⟩ := physical_exact_cusp_depth hD hpD hmu hy₀
  have hneg : (p : ℤ)^s ∣ -S := Int.dvd_neg.mpr hpS
  have Hm := (physical_difference_depth hp hs hD (neg_ne_zero.mpr hS) hneg hyu hm hym hy₀).1
  have Hp := (physical_difference_depth hp hs hD hS hpS hyu hpp hyp hy₀).1
  exact pow_dvd_of_cusp_smul_depth (pow_dvd_pow_of_dvd hpD 2) hP₀
    (depth_of_coefficient_sum hs Hm Hp hrel)

/-- At the valuation of the transverse step, the full `p`-part divides `C`. -/
theorem full_cusp_coefficient_sum_dvd_at_valuation (hp : 2 < p)
    {D m S ym yp y₀ : ℤ} (hD : D ≠ 0) (hS : S ≠ 0) (hpD : (p : ℤ) ∣ D)
    (hpS : (p : ℤ) ∣ S) (hmu : ¬ (p : ℤ) ∣ m)
    (hm : (p : ℤ) ∣ ym-y₀) (hpp : (p : ℤ) ∣ yp-y₀)
    (hym : ym^2=(m+(-S))^3-D^2*(m+(-S))) (hyp : yp^2=(m+S)^3-D^2*(m+S))
    (hy₀ : y₀^2=m^3-D^2*m) {a b c : ℤ}
    (hrel : a • intPoint hD hym + b • intPoint hD hy₀ + c • intPoint hD hyp = 0) :
    (p : ℤ)^(padicValInt p S) ∣ a+b+c := by
  have hs : 1 ≤ padicValInt p S := ((padicValInt_dvd_iff 1 S).mp (by simpa using hpS)).resolve_left hS
  exact full_cusp_coefficient_sum_dvd hp hs hD hS hpD (padicValInt_dvd S) hmu hm hpp hym hyp hy₀ hrel

/-- The same full-depth constraint survives a prime-to-`p` annihilator. -/
theorem full_cusp_coefficient_sum_dvd_of_killed (hp : 2 < p) {s : ℕ} (hs : 0 < s)
    {D m S ym yp y₀ : ℤ} (hD : D ≠ 0) (hS : S ≠ 0) (hpD : (p : ℤ) ∣ D)
    (hpS : (p : ℤ)^s ∣ S) (hmu : ¬ (p : ℤ) ∣ m)
    (hm : (p : ℤ) ∣ ym-y₀) (hpp : (p : ℤ) ∣ yp-y₀)
    (hym : ym^2=(m+(-S))^3-D^2*(m+(-S))) (hyp : yp^2=(m+S)^3-D^2*(m+S))
    (hy₀ : y₀^2=m^3-D^2*m) {a b c k : ℤ} (hk : ¬ (p : ℤ) ∣ k)
    (hkill : k • (a • intPoint hD hym + b • intPoint hD hy₀ + c • intPoint hD hyp) = 0) :
    (p : ℤ)^s ∣ a+b+c := by
  have hr : (k*a) • intPoint hD hym + (k*b) • intPoint hD hy₀ + (k*c) • intPoint hD hyp = 0 := by
    simpa only [zsmul_add, mul_smul] using hkill
  have hdvd := full_cusp_coefficient_sum_dvd hp hs hD hS hpD hpS hmu hm hpp hym hyp hy₀ hr
  have hcop : IsCoprime (p : ℤ) k := by
    rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast,
      (Fact.out : p.Prime).coprime_iff_not_dvd, ← Int.natCast_dvd]
    exact hk
  apply hcop.pow_left.dvd_of_dvd_mul_left
  simpa only [mul_add] using hdvd

#print axioms exact_depth_prime_smul
#print axioms cusp_exact_depth_prime_smul
#print axioms pow_dvd_of_exact_depth_smul
#print axioms pow_dvd_of_cusp_smul_depth
#print axioms full_cusp_coefficient_sum_dvd
#print axioms full_cusp_coefficient_sum_dvd_at_valuation
#print axioms full_cusp_coefficient_sum_dvd_of_killed

end MagicSquareAxisRankPhysicalSecant
