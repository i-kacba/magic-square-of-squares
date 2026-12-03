import MagicSquareResearch.AxisRankPhysicalSecantFullDepthDyadic
import MagicSquareResearch.Primitive

/-! The dyadic zero-sum coefficient constraint on an integral physical axis. -/

namespace MagicSquareAxisRankPhysicalSecant

open MagicSquareAxisRankProgression (E)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem dyadic_coprime {x : ℤ} (hx : ¬ (2 : ℤ) ∣ x) : IsCoprime (2 : ℤ) x := by
  change IsCoprime ((2 : ℕ) : ℤ) x
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast,
    Nat.prime_two.coprime_iff_not_dvd, ← Int.natCast_dvd]
  exact hx

/-- At offset depth `r+1`, multiplying the parameter by `2y₀` gives the
offset modulo `2^(2r)`. The extra factor two allows use of the depth-`r`
parameter homomorphism at its usual precision. -/
private theorem dyadic_secant_error {r : ℕ} (hr : 0 < r) {D m u y y₀ : ℤ}
    (hD : D ≠ 0) (hu : u ≠ 0) (hpow : (2 : ℤ)^(r+1) ∣ u)
    (hy₀p : ¬ (2 : ℤ) ∣ y₀) (hori : (4 : ℤ) ∣ y-y₀)
    (hy : y^2=(m+u)^3-D^2*(m+u)) (hy₀ : y₀^2=m^3-D^2*m) :
    Small 2 (2*r) (2*(y₀ : ℚ)*parameter (intPoint hD hy - intPoint hD hy₀)-u) := by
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
  have hsq : (y+y₀)*(y-y₀) = u*((m+u)^2+(m+u)*m+m^2-D^2) := by
    linear_combination hy - hy₀
  have hfactor : L*(y-y₀) = v*((m+u)^2+(m+u)*m+m^2-D^2) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    calc
      2*(L*(y-y₀)) = (y+y₀)*(y-y₀) := by rw [hl, mul_assoc]
      _ = _ := by rw [hsq, huv, mul_assoc]
  have hydiv : (2 : ℤ)^r ∣ y-y₀ := (dyadic_coprime hL).pow_left.dvd_of_dvd_mul_left
    (by rw [hfactor]; exact hv.mul_right _)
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
  have hBmod : (B : ZMod 2) = (L : ZMod 2)^3 := by
    have hv0 := (ZMod.intCast_zmod_eq_zero_iff_dvd v 2).mpr hv₂
    simp [B, hv0, pow_succ, mul_assoc]
  have unit : UnitLift 2 (B : ℚ) := UnitLift.of_int (fun h => by
    have hB0 := (ZMod.intCast_zmod_eq_zero_iff_dvd B 2).mpr h
    rw [hBmod] at hB0
    exact (pow_ne_zero 3 (mt (ZMod.intCast_zmod_eq_zero_iff_dvd L 2).mp hL)) hB0)
  have hBq := unit.ne_zero
  have hb : secantB m u y y₀ ≠ 0 := by
    rw [hB]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hBq)
  have ht : parameter (intPoint hD hy - intPoint hD hy₀) = (v : ℚ)*A/B := by
    rw [parameter_difference hD hu hy hy₀ hb, hA, hB, huv]
    push_cast
    field_simp [hBq]
    ring
  have hnum : (2 : ℤ)^r ∣ 2*y₀*A-2*B := by
    have eq : 2*y₀*A-2*B =
        -(y-y₀)*L^2 + v*(2*((2*(m+u)+m)*L-(m+u+m)*y₀)*v-2*y*v^2) := by
      dsimp only [A, B]
      linear_combination L^2*hl
    rw [eq]
    exact dvd_add ((Int.dvd_neg.mpr hydiv).mul_right _) (hv.mul_right _)
  have he : 2*(y₀ : ℚ)*parameter (intPoint hD hy - intPoint hD hy₀)-u =
      ((v*(2*y₀*A-2*B) : ℤ) : ℚ)/B := by
    rw [ht, huv]
    push_cast
    field_simp [hBq]
  rw [he]
  have h := ((Small.int_iff (p := 2) r v).mpr hv).mul
    ((Small.int_iff (p := 2) r (2*y₀*A-2*B)).mpr hnum)
  simpa only [two_mul, Int.cast_mul] using h.div_unit unit

private theorem dyadic_parameterMod {r : ℕ} (hr : 0 < r) {D m u y y₀ : ℤ}
    (hD : D ≠ 0) (hu : u ≠ 0) (hpow : (2 : ℤ)^(r+1) ∣ u)
    (hy₀p : ¬ (2 : ℤ) ∣ y₀) (hori : (4 : ℤ) ∣ y-y₀)
    (hy : y^2=(m+u)^3-D^2*(m+u)) (hy₀ : y₀^2=m^3-D^2*m) :
    let Q : depthSubgroup 2 r hr D :=
      ⟨_, physical_dyadic_difference_depth hr hD hu hpow hy₀p hori hy hy₀⟩
    ((2*y₀ : ℤ) : ZMod (2^(2*r)))*parameterMod hr D Q = (u : ZMod (2^(2*r))) := by
  intro Q
  let z : ℤ_[2] := ((2*y₀ : ℤ) : ℤ_[2])*parameterLift Q - (u : ℤ_[2])
  have hz : (z : ℚ_[2]) = ((2*(y₀ : ℚ)*parameter (Q : (E (D : ℚ)).Point)-u : ℚ) : ℚ_[2]) := by
    have htwo : ((2*y₀ : ℤ) : ℚ) = 2*(y₀ : ℚ) := by
      rw [two_mul, Int.cast_add, two_mul]
    rw [← htwo]
    simp only [z, PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_intCast, coe_parameterLift,
      Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast]
  have hdvd := (Small.of_lift hz).mp (dyadic_secant_error hr hD hu hpow hy₀p hori hy hy₀)
  have h0 := (toZModPow_eq_zero_iff z).mpr hdvd
  apply sub_eq_zero.mp
  change ((2*y₀ : ℤ) : ZMod (2^(2*r)))*PadicInt.toZModPow (2*r) (parameterLift Q) -
    (u : ZMod (2^(2*r))) = 0
  simpa only [z, map_sub, map_mul, map_intCast] using h0

/-- In a zero-sum affine relation on the physical curve, with the ordinates
oriented modulo four, the endpoint difference is divisible by `2^(s-2)`
when the nonzero transverse step has exact dyadic valuation `s ≥ 2`. -/
theorem dyadic_endpoint_coefficient_difference_dvd {s : ℕ} (hs : 2 ≤ s)
    {D m S ym yp y₀ k : ℤ} (hD : D ≠ 0) (hS : S ≠ 0) (hstep : S = (2 : ℤ)^s*k)
    (hk : ¬ (2 : ℤ) ∣ k) (hy₀p : ¬ (2 : ℤ) ∣ y₀)
    (hm : (4 : ℤ) ∣ ym-y₀) (hpp : (4 : ℤ) ∣ yp-y₀)
    (hym : ym^2=(m+(-S))^3-D^2*(m+(-S))) (hyp : yp^2=(m+S)^3-D^2*(m+S))
    (hy₀ : y₀^2=m^3-D^2*m) {a b c : ℤ} (hzero : a+b+c = 0)
    (hrel : a • intPoint hD hym + b • intPoint hD hy₀ + c • intPoint hD hyp = 0) :
    (2 : ℤ)^(s-2) ∣ c-a := by
  let r := s-1
  have hr : 0 < r := by dsimp [r]; omega
  have hrs : r+1 = s := by dsimp [r]; omega
  have hpos : (2 : ℤ)^(r+1) ∣ S := ⟨k, by rw [hrs, hstep]⟩
  have hneg : (2 : ℤ)^(r+1) ∣ -S := Int.dvd_neg.mpr hpos
  let P₀ := intPoint hD hy₀
  let P₁ := intPoint hD hym
  let P₂ := intPoint hD hyp
  let H := depthSubgroup 2 r hr D
  change a • P₁+b • P₀+c • P₂ = 0 at hrel
  let U : H := ⟨P₁-P₀, physical_dyadic_difference_depth hr hD (neg_ne_zero.mpr hS) hneg hy₀p hm hym hy₀⟩
  let V : H := ⟨P₂-P₀, physical_dyadic_difference_depth hr hD hS hpos hy₀p hpp hyp hy₀⟩
  have split : a • U+c • V = 0 := by
    apply Subtype.ext
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, ZeroMemClass.coe_zero]
    change a • (P₁-P₀)+c • (P₂-P₀) = 0
    calc
      _ = a • P₁+b • P₀+c • P₂ - (a+b+c) • P₀ := by
        simp only [zsmul_sub, add_zsmul]
        abel
      _ = 0 := by simp [hrel, hzero]
  let F := ZMod (2^(2*r))
  let f := parameterMod (p := 2) hr D
  have hsum : (a : F)*f U+(c : F)*f V = 0 := by
    simpa only [map_add, map_zsmul, map_zero, zsmul_eq_mul] using congrArg f split
  have hU : (2*(y₀ : F))*f U = -(S : F) := by
    simpa only [Int.cast_mul, Int.cast_ofNat, Int.cast_neg] using
      dyadic_parameterMod hr hD (neg_ne_zero.mpr hS) hneg hy₀p hm hym hy₀
  have hV : (2*(y₀ : F))*f V = (S : F) := by
    simpa only [Int.cast_mul, Int.cast_ofNat] using
      dyadic_parameterMod hr hD hS hpos hy₀p hpp hyp hy₀
  have hcast : (((c-a)*S : ℤ) : F) = 0 := by
    change (((c-a)*S : ℤ) : ZMod (2^(2*r))) = 0
    rw [Int.cast_mul, Int.cast_sub]
    linear_combination (2*(y₀ : F))*hsum - (a : F)*hU - (c : F)*hV
  have hdiv : (2 : ℤ)^(2*r) ∣ (c-a)*S := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((c-a)*S) (2^(2*r))).mp hcast
  have hcancel : (2 : ℤ)^(s-2) ∣ (c-a)*k := by
    have he : 2*r = s+(s-2) := by dsimp [r]; omega
    rw [hstep, he, pow_add] at hdiv
    apply (mul_dvd_mul_iff_left (pow_ne_zero s (by norm_num : (2 : ℤ) ≠ 0))).mp
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hdiv
  exact (dyadic_coprime hk).pow_left.dvd_of_dvd_mul_right hcancel

/-- On a primitive square board, the odd center root supplies the unit
ordinate on the physical axis with even step `D`. The point equations,
orientation and affine relation are supplied explicitly. -/
theorem dyadic_endpoint_coefficient_difference_dvd_of_primitive {e s : ℕ} (hs : 2 ≤ s)
    {D S ym yp y₀ k : ℤ}
    (hprim : MagicSquareCenter.Primitive (MagicSquareCenter.grid ((e : ℤ)^2) D S))
    (hsq : ∀ i j, MagicSquareCenter.PositiveSquare (MagicSquareCenter.grid ((e : ℤ)^2) D S i j))
    (hD : D ≠ 0) (hS : S ≠ 0) (hDe : (2 : ℤ) ∣ D)
    (hstep : S = (2 : ℤ)^s*k) (hk : ¬ (2 : ℤ) ∣ k)
    (hm : (4 : ℤ) ∣ ym-y₀) (hpp : (4 : ℤ) ∣ yp-y₀)
    (hym : ym^2=((e : ℤ)^2+(-S))^3-D^2*((e : ℤ)^2+(-S)))
    (hyp : yp^2=((e : ℤ)^2+S)^3-D^2*((e : ℤ)^2+S))
    (hy₀ : y₀^2=((e : ℤ)^2)^3-D^2*(e : ℤ)^2) {a b c : ℤ} (hzero : a+b+c = 0)
    (hrel : a • intPoint hD hym + b • intPoint hD hy₀ + c • intPoint hD hyp = 0) :
    (2 : ℤ)^(s-2) ∣ c-a := by
  have he : Odd (e : ℤ) := by exact_mod_cast MagicSquareCenter.primitive_center_odd hprim hsq
  have hmu : ¬ (2 : ℤ) ∣ (e : ℤ)^2 := by
    have ho : Odd ((e : ℤ)^2) := he.pow
    rw [Int.odd_iff] at ho
    omega
  have hyu := (physical_exact_cusp_depth (p := 2) hD hDe hmu hy₀).1
  exact dyadic_endpoint_coefficient_difference_dvd hs hD hS hstep hk hyu hm hpp hym hyp hy₀ hzero hrel

#print axioms dyadic_endpoint_coefficient_difference_dvd
#print axioms dyadic_endpoint_coefficient_difference_dvd_of_primitive

end MagicSquareAxisRankPhysicalSecant
