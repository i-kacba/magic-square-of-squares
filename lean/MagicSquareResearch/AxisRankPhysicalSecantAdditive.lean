import MagicSquareResearch.AxisRankPhysicalSecantChart
import Mathlib.NumberTheory.Padics.RingHoms

/-! The filtration near infinity and its additive first parameter. -/

namespace MagicSquareAxisRankPhysicalSecant

open MagicSquareAxisRankProgression (E)
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {p : ℕ} [Fact p.Prime]

/-- A rational number in `p^n ℤ_p`. -/
def Small (p : ℕ) [Fact p.Prime] (n : ℕ) (x : ℚ) : Prop :=
  ∃ z : ℤ_[p], (x : ℚ_[p]) = (p : ℚ_[p])^n*z

namespace Small

theorem zero (n : ℕ) : Small p n 0 := ⟨0, by simp⟩

theorem of_lift {n : ℕ} {x : ℚ} {z : ℤ_[p]} (hz : (z : ℚ_[p]) = (x : ℚ_[p])) :
    Small p n x ↔ (p : ℤ_[p])^n ∣ z := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w, PadicInt.ext (by simpa [hz] using hw)⟩
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    rw [← hz, hw]
    simp

theorem int_iff (n : ℕ) (x : ℤ) : Small p n (x : ℚ) ↔ (p : ℤ)^n ∣ x := by
  rw [of_lift (z := (x : ℤ_[p])) (by simp), PadicInt.pow_p_dvd_int_iff]

theorem int (x : ℤ) : Small p 0 (x : ℚ) := (int_iff 0 x).mpr (by simp)

theorem add {n : ℕ} {x y : ℚ} (hx : Small p n x) (hy : Small p n y) : Small p n (x+y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a+b, by rw [Rat.cast_add, ha, hb, PadicInt.coe_add, mul_add]⟩

theorem neg {n : ℕ} {x : ℚ} (hx : Small p n x) : Small p n (-x) := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨-a, by rw [Rat.cast_neg, ha, PadicInt.coe_neg, mul_neg]⟩

theorem sub {n : ℕ} {x y : ℚ} (hx : Small p n x) (hy : Small p n y) : Small p n (x-y) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

theorem mul {m n : ℕ} {x y : ℚ} (hx : Small p m x) (hy : Small p n y) : Small p (m+n) (x*y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a*b, ?_⟩
  rw [Rat.cast_mul, ha, hb, PadicInt.coe_mul, pow_add]
  ring

theorem pow {n : ℕ} {x : ℚ} (hx : Small p n x) (k : ℕ) : Small p (n*k) (x^k) := by
  obtain ⟨a, ha⟩ := hx
  exact ⟨a^k, by rw [Rat.cast_pow, ha, mul_pow, pow_mul, PadicInt.coe_pow]⟩

theorem weaken {m n : ℕ} {x : ℚ} (h : Small p n x) (hmn : m ≤ n) : Small p m x := by
  obtain ⟨a, ha⟩ := h
  refine ⟨(p : ℤ_[p])^(n-m)*a, ?_⟩
  rw [ha, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, ← mul_assoc, ← pow_add]
  rw [Nat.add_sub_of_le hmn]

end Small

/-- A rational number whose image in `ℚ_p` is a unit of `ℤ_p`. -/
def UnitLift (p : ℕ) [Fact p.Prime] (x : ℚ) : Prop :=
  ∃ u : ℤ_[p]ˣ, (x : ℚ_[p]) = ((u : ℤ_[p]) : ℚ_[p])

namespace UnitLift

theorem ne_zero {x : ℚ} (h : UnitLift p x) : x ≠ 0 := by
  rintro rfl
  obtain ⟨u, hu⟩ := h
  exact u.ne_zero (PadicInt.coe_eq_zero.mp (by simpa using hu.symm))

theorem of_int {x : ℤ} (h : ¬ (p : ℤ) ∣ x) : UnitLift p (x : ℚ) := by
  have hu : IsUnit (x : ℤ_[p]) := by
    by_contra hn
    exact h ((PadicInt.norm_int_lt_one_iff_dvd x).mp (PadicInt.not_isUnit_iff.mp hn))
  obtain ⟨u, hu⟩ := hu
  exact ⟨u, by rw [hu]; simp⟩

theorem one_sub {n : ℕ} {x : ℚ} (h : Small p n x) (hn : 0 < n) : UnitLift p (1-x) := by
  obtain ⟨z, hz⟩ := h
  let v : ℤ_[p] := (p : ℤ_[p])^n*z
  have hdiv : (p : ℤ_[p]) ∣ v := (dvd_pow_self _ hn.ne').mul_right _
  have hnon : v ∈ nonunits ℤ_[p] :=
    PadicInt.mem_nonunits.mpr ((PadicInt.norm_lt_one_iff_dvd v).mpr hdiv)
  obtain ⟨u, hu⟩ := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits v hnon
  refine ⟨u, ?_⟩
  rw [hu]
  simp [v, hz]

end UnitLift

theorem Small.div_unit {n : ℕ} {x d : ℚ} (hx : Small p n x) (hd : UnitLift p d) :
    Small p n (x/d) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨u, hu⟩ := hd
  let U := Units.map (PadicInt.Coe.ringHom (p := p)).toMonoidHom u
  have hinv : (((u : ℤ_[p]) : ℚ_[p]))⁻¹ = ((↑u⁻¹ : ℤ_[p]) : ℚ_[p]) := by
    change (↑U : ℚ_[p])⁻¹ = (↑(U⁻¹) : ℚ_[p])
    rw [Units.val_inv_eq_inv_val]
  refine ⟨a*(↑u⁻¹ : ℤ_[p]), ?_⟩
  rw [Rat.cast_div, ha, hu, PadicInt.coe_mul, div_eq_mul_inv, mul_assoc, hinv]

local notation "t" => parameter
local notation "w" => chartW

/-- The chart test for depth `s`: `[t:-1:w]` with `t ∈ p^s ℤ_p`, `w ∈ p^(3s) ℤ_p`. -/
def HasDepth (p : ℕ) [Fact p.Prime] (s : ℕ) {D : ℚ} (P : (E D).Point) : Prop :=
  InInfinityChart P ∧ Small p s (t P) ∧ Small p (3*s) (w P)

private theorem depth_zero (s : ℕ) (D : ℤ) : HasDepth p s (0 : (E (D : ℚ)).Point) :=
  ⟨Or.inl rfl, Small.zero _, Small.zero _⟩

private theorem depth_neg {s : ℕ} {D : ℤ} {P : (E (D : ℚ)).Point} (h : HasDepth p s P) :
    HasDepth p s (-P) := by
  obtain ⟨hP, ht, hw⟩ := h
  obtain ⟨htn, hwn⟩ := chart_neg P
  refine ⟨?_, by rw [htn]; exact ht.neg, by rw [hwn]; exact hw.neg⟩
  rcases hP with hz | hn
  · exact Or.inl (by simp [hz])
  · exact Or.inr (by rw [hwn]; exact neg_ne_zero.mpr hn)

/-- At positive depth, integrality of `w` already implies the cubic depth bound. -/
theorem hasDepth_of_integral_w {s : ℕ} (hs : 0 < s) {D : ℤ} {P : (E (D : ℚ)).Point}
    (hP : InInfinityChart P) (ht : Small p s (t P)) (hw : Small p 0 (w P)) :
    HasDepth p s P := by
  cases P with
  | zero => exact depth_zero s D
  | some x y f =>
    let P := Point.some _ _ f
    let a := -((D : ℚ)^2)
    have hy : y ≠ 0 := by
      intro h
      exact hP.elim (some_ne_zero f) (by simp [chartW, h])
    have hcurve : w P = (t P)^3+a*t P*(w P)^2 := chart_equation f hy
    have ha : Small p 0 a := by simpa [a] using ((Small.int (p := p) D).pow 2).neg
    have hden : UnitLift p (1-a*t P*w P) := by
      apply UnitLift.one_sub ((ha.mul ht).mul hw)
      omega
    have hEq : w P = (t P)^3/(1-a*t P*w P) := by
      apply (eq_div_iff hden.ne_zero).mpr
      linear_combination hcurve
    have hh : Small p (3*s) (w P) := by
      rw [hEq]
      simpa only [Nat.mul_comm s 3] using (ht.pow 3).div_unit hden
    exact ⟨hP, ht, hh⟩

/-- Closure of the depth group and divisibility of the addition error.
The computation gives precision `5s` for the short model. -/
theorem depth_add {s : ℕ} (hs : 0 < s) {D : ℤ} {P Q : (E (D : ℚ)).Point}
    (hP : HasDepth p s P) (hQ : HasDepth p s Q) :
    HasDepth p s (P+Q) ∧ Small p (5*s) (t (P+Q)-(t P+t Q)) := by
  cases P with
  | zero =>
    change HasDepth p s (0+Q) ∧ Small p (5*s) (t (0+Q)-(0+t Q))
    simpa using And.intro hQ (Small.zero (p := p) (5*s))
  | some x₁ y₁ f₁ =>
    cases Q with
    | zero =>
      change HasDepth p s (Point.some _ _ f₁+0) ∧
        Small p (5*s) (t (Point.some _ _ f₁+0)-(t (Point.some _ _ f₁)+0))
      simpa using And.intro hP (Small.zero (p := p) (5*s))
    | some x₂ y₂ f₂ =>
      let P := Point.some _ _ f₁
      let Q := Point.some _ _ f₂
      let a := -((D : ℚ)^2)
      let l := chartSlope P Q
      let b := chartIntercept P Q
      have hy₁ : y₁ ≠ 0 := by
        intro h
        exact hP.1.elim (some_ne_zero f₁) (by simp [chartW, h])
      have hy₂ : y₂ ≠ 0 := by
        intro h
        exact hQ.1.elim (some_ne_zero f₂) (by simp [chartW, h])
      obtain ⟨_, htP, hwP⟩ := hP
      obtain ⟨_, htQ, hwQ⟩ := hQ
      have ha : Small p 0 a := by simpa [a] using ((Small.int (p := p) D).pow 2).neg
      have hd : UnitLift p (chartDen P Q) := by
        apply UnitLift.one_sub ((ha.mul htQ).mul (hwP.add hwQ))
        omega
      have hl : Small p (s*2) l := by
        apply Small.div_unit _ hd
        have hmid : Small p (s*2) (t P*t Q) := by simpa [Nat.mul_two] using htP.mul htQ
        exact (((htP.pow 2).add hmid).add (htQ.pow 2)).add
          ((ha.mul (hwP.pow 2)).weaken (by omega))
      have hb : Small p (3*s) b := hwP.sub ((hl.mul htP).weaken (by omega))
      have hc : UnitLift p (1+a*l^2) := by
        simpa [sub_neg_eq_add] using
          UnitLift.one_sub (ha.mul (hl.pow 2)).neg (by omega)
      obtain ⟨hC, hT, hW⟩ := chart_add_finite hy₁ hy₂ hd.ne_zero hc.ne_zero
      change t (P+Q) = t P+t Q+2*a*l*b/(1+a*l^2) at hT
      change w (P+Q) = l*t (P+Q)-b at hW
      have he : Small p (5*s) (2*a*l*b/(1+a*l^2)) := by
        have htwo : Small p 0 2 := by simpa using Small.int (p := p) 2
        exact (((htwo.mul ha).mul hl).mul hb).div_unit hc |>.weaken (by omega)
      have ht : Small p s (t (P+Q)) := by rw [hT]; exact (htP.add htQ).add (he.weaken (by omega))
      have hw : Small p (3*s) (w (P+Q)) := by
        rw [hW]
        exact ((hl.mul ht).weaken (by omega)).sub hb
      refine ⟨⟨hC, ht, hw⟩, ?_⟩
      rw [hT, add_sub_cancel_left]
      exact he

/-- The subgroup of rational physical-curve points in the indicated depth. -/
def depthSubgroup (p : ℕ) [Fact p.Prime] (s : ℕ) (hs : 0 < s) (D : ℤ) :
    AddSubgroup (E (D : ℚ)).Point where
  carrier := {P | HasDepth p s P}
  zero_mem' := depth_zero s D
  add_mem' hP hQ := (depth_add hs hP hQ).1
  neg_mem' hP := depth_neg hP

/-- The `p`-adic integral representative of `t` on the subgroup. -/
noncomputable def parameterLift {s : ℕ} {hs : 0 < s} {D : ℤ} (P : depthSubgroup p s hs D) :
    ℤ_[p] :=
  (p : ℤ_[p])^s*(show Small p s (t (P : (E (D : ℚ)).Point)) from P.property.2.1).choose

@[simp] theorem coe_parameterLift {s : ℕ} {hs : 0 < s} {D : ℤ} (P : depthSubgroup p s hs D) :
    (parameterLift P : ℚ_[p]) = ((t (P : (E (D : ℚ)).Point) : ℚ) : ℚ_[p]) := by
  simpa [parameterLift] using
    (show Small p s (t (P : (E (D : ℚ)).Point)) from P.property.2.1).choose_spec.symm

theorem toZModPow_eq_zero_iff {n : ℕ} (z : ℤ_[p]) :
    PadicInt.toZModPow n z = 0 ↔ (p : ℤ_[p])^n ∣ z := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

/-- The physical parameter at depth `s` modulo `p^(2s)`, as a group homomorphism. -/
noncomputable def parameterMod {s : ℕ} (hs : 0 < s) (D : ℤ) :
    depthSubgroup p s hs D →+ ZMod (p^(2*s)) where
  toFun P := PadicInt.toZModPow (2*s) (parameterLift P)
  map_zero' := by
    have h : parameterLift (0 : depthSubgroup p s hs D) = 0 := by
      apply PadicInt.ext
      rw [coe_parameterLift]
      rfl
    simp [h]
  map_add' P Q := by
    change PadicInt.toZModPow (2*s) (parameterLift (P+Q)) =
      PadicInt.toZModPow (2*s) (parameterLift P) + PadicInt.toZModPow (2*s) (parameterLift Q)
    rw [← map_add, ← sub_eq_zero, ← map_sub, toZModPow_eq_zero_iff]
    have h := (depth_add hs P.property Q.property).2.weaken (show 2*s ≤ 5*s by omega)
    exact (Small.of_lift (by simp [AddSubgroup.coe_add])).mp h

#print axioms hasDepth_of_integral_w
#print axioms depth_add
#print axioms parameterMod

end MagicSquareAxisRankPhysicalSecant
