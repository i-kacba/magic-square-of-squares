import MagicSquareResearch.AxisRankPhysicalSecantAdditive

/-! The additive smooth-cusp parameter on the rational physical curve. -/

namespace MagicSquareAxisRankPhysicalSecant

open MagicSquareAxisRankProgression (E)
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

variable {p n : ℕ} [Fact p.Prime]

local notation "t" => parameter
local notation "w" => chartW

private theorem cuspCoefficient {D : ℤ} (hD : (p : ℤ)^n ∣ D^2) :
    Small p n (-((D : ℚ)^2)) := by
  simpa only [Int.cast_pow] using ((Small.int_iff n (D^2)).mpr hD).neg

/-- The integral infinity chart reduces to `[t:-1:t^3]` modulo `p^n` when
the short Weierstrass coefficient vanishes modulo `p^n`. -/
theorem cusp_chart_equation {D : ℤ} (hD : (p : ℤ)^n ∣ D^2) {P : (E (D : ℚ)).Point}
    (hP : HasDepth p 0 P) : Small p n (w P-(t P)^3) := by
  cases P with
  | zero =>
    change Small p n (0-(0 : ℚ)^3)
    simpa using Small.zero (p := p) n
  | some x y f =>
    let P := Point.some _ _ f
    have hy : y ≠ 0 := by
      intro h
      exact hP.1.elim (some_ne_zero f) (by simp [chartW, h])
    have eq : w P = (t P)^3 + (-((D : ℚ)^2))*t P*(w P)^2 := chart_equation f hy
    change Small p n (w P-(t P)^3)
    rw [eq, add_sub_cancel_left]
    simpa using ((cuspCoefficient hD).mul hP.2.1).mul (hP.2.2.pow 2)

/-- The integral chart is closed under addition and the parameter is additive
modulo `p^n`. The chart law includes a sum equal to infinity. -/
theorem cusp_chart_add (hn : 0 < n) {D : ℤ} (hD : (p : ℤ)^n ∣ D^2)
    {P Q : (E (D : ℚ)).Point} (hP : HasDepth p 0 P) (hQ : HasDepth p 0 Q) :
    HasDepth p 0 (P+Q) ∧ Small p n (t (P+Q)-(t P+t Q)) := by
  cases P with
  | zero =>
    change HasDepth p 0 (0+Q) ∧ Small p n (t (0+Q)-(0+t Q))
    simpa using And.intro hQ (Small.zero (p := p) n)
  | some x₁ y₁ f₁ =>
    cases Q with
    | zero =>
      change HasDepth p 0 (Point.some _ _ f₁+0) ∧
        Small p n (t (Point.some _ _ f₁+0)-(t (Point.some _ _ f₁)+0))
      simpa using And.intro hP (Small.zero (p := p) n)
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
      have ha : Small p n a := cuspCoefficient hD
      have hd : UnitLift p (chartDen P Q) := by
        apply UnitLift.one_sub ((ha.mul htQ).mul (hwP.add hwQ))
        simpa using hn
      have hl : Small p 0 l := by
        apply Small.div_unit _ hd
        exact (((htP.pow 2).add (htP.mul htQ)).add (htQ.pow 2)).add
          ((ha.weaken (Nat.zero_le n)).mul (hwP.pow 2))
      have hb : Small p 0 b := hwP.sub (hl.mul htP)
      have hc : UnitLift p (1+a*l^2) := by
        simpa [sub_neg_eq_add] using UnitLift.one_sub (ha.mul (hl.pow 2)).neg (by simpa using hn)
      obtain ⟨hC, hT, hW⟩ := chart_add_finite hy₁ hy₂ hd.ne_zero hc.ne_zero
      change t (P+Q) = t P+t Q+2*a*l*b/(1+a*l^2) at hT
      change w (P+Q) = l*t (P+Q)-b at hW
      have he : Small p n (2*a*l*b/(1+a*l^2)) := by
        have htwo : Small p 0 2 := by simpa using Small.int (p := p) 2
        simpa using (((htwo.mul ha).mul hl).mul hb).div_unit hc
      have ht : Small p 0 (t (P+Q)) := by
        rw [hT]
        exact (htP.add htQ).add (he.weaken (Nat.zero_le n))
      have hw : Small p 0 (w (P+Q)) := by
        rw [hW]
        exact (hl.mul ht).sub hb
      refine ⟨⟨hC, ht, hw⟩, ?_⟩
      rw [hT, add_sub_cancel_left]
      exact he

/-- Rational points with integral chart coordinates `[t:-1:w]`, including infinity. -/
def cuspSubgroup (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) {D : ℤ}
    (hD : (p : ℤ)^n ∣ D^2) : AddSubgroup (E (D : ℚ)).Point where
  carrier := {P | HasDepth p 0 P}
  zero_mem' := ⟨Or.inl rfl, Small.zero _, Small.zero _⟩
  add_mem' hP hQ := (cusp_chart_add hn hD hP hQ).1
  neg_mem' {P} h := by
    obtain ⟨hP, ht, hw⟩ := h
    obtain ⟨htn, hwn⟩ := chart_neg P
    refine ⟨?_, by rw [htn]; exact ht.neg, by rw [hwn]; exact hw.neg⟩
    rcases hP with hz | hn
    · exact Or.inl (by simp [hz])
    · exact Or.inr (by rw [hwn]; exact neg_ne_zero.mpr hn)

private noncomputable def cuspLift {D : ℤ} {hn : 0 < n} {hD : (p : ℤ)^n ∣ D^2}
    (P : cuspSubgroup p hn hD) : ℤ_[p] :=
  (show Small p 0 (t (P : (E (D : ℚ)).Point)) from P.property.2.1).choose

@[simp] private theorem coe_cuspLift {D : ℤ} {hn : 0 < n} {hD : (p : ℤ)^n ∣ D^2}
    (P : cuspSubgroup p hn hD) : (cuspLift P : ℚ_[p]) = ((t (P : (E (D : ℚ)).Point) : ℚ) : ℚ_[p]) := by
  simpa [cuspLift] using
    (show Small p 0 (t (P : (E (D : ℚ)).Point)) from P.property.2.1).choose_spec.symm

/-- Reduction of the smooth-cusp parameter into the additive group modulo `p^n`. -/
noncomputable def cuspParameterMod (hn : 0 < n) {D : ℤ} (hD : (p : ℤ)^n ∣ D^2) :
    cuspSubgroup p hn hD →+ ZMod (p^n) where
  toFun P := PadicInt.toZModPow n (cuspLift P)
  map_zero' := by
    have h : cuspLift (0 : cuspSubgroup p hn hD) = 0 := by
      apply PadicInt.ext
      rw [coe_cuspLift]
      rfl
    simp [h]
  map_add' P Q := by
    change PadicInt.toZModPow n (cuspLift (P+Q)) =
      PadicInt.toZModPow n (cuspLift P) + PadicInt.toZModPow n (cuspLift Q)
    rw [← map_add, ← sub_eq_zero, ← map_sub, toZModPow_eq_zero_iff]
    exact (Small.of_lift (by simp [AddSubgroup.coe_add])).mp
      (cusp_chart_add hn hD P.property Q.property).2

/-- An integral physical point with a unit ordinate lies in the cusp chart. -/
theorem physical_mem_cusp_chart {D x y : ℤ} (hD : D ≠ 0) (hyu : ¬ (p : ℤ) ∣ y)
    (hy : y^2=x^3-D^2*x) : HasDepth p 0 (intPoint hD hy) := by
  have hunit := UnitLift.of_int hyu
  have hw : w (intPoint hD hy) = -1/(y : ℚ) := rfl
  have ht : t (intPoint hD hy) = -(x : ℚ)/(y : ℚ) := rfl
  refine ⟨Or.inr (by rw [hw]; exact div_ne_zero (by norm_num) hunit.ne_zero), ?_, ?_⟩
  · rw [ht]
    exact (Small.int x).neg.div_unit hunit
  · rw [hw]
    have hm : Small p 0 (-1) := by simpa using Small.int (p := p) (-1)
    exact hm.div_unit hunit

/-- The additive cusp residue of an integral physical point satisfies `y*t = -x`. -/
theorem physical_cuspParameterMod_mul_y (hn : 0 < n) {D x y : ℤ} (hD : D ≠ 0)
    (hDp : (p : ℤ)^n ∣ D^2) (hyu : ¬ (p : ℤ) ∣ y) (hy : y^2=x^3-D^2*x) :
    let P : cuspSubgroup p hn hDp := ⟨_, physical_mem_cusp_chart hD hyu hy⟩
    (y : ZMod (p^n))*cuspParameterMod hn hDp P = -(x : ZMod (p^n)) := by
  intro P
  have hunit := UnitLift.of_int hyu
  have hq : (y : ℚ)*t (P : (E (D : ℚ)).Point) = -(x : ℚ) := by
    change (y : ℚ)*(-(x : ℚ)/(y : ℚ)) = -(x : ℚ)
    field_simp [hunit.ne_zero]
  have hi : (y : ℤ_[p])*cuspLift P = ((-x : ℤ) : ℤ_[p]) := by
    apply PadicInt.ext
    simpa only [PadicInt.coe_mul, PadicInt.coe_neg, PadicInt.coe_intCast, coe_cuspLift, Rat.cast_mul,
      Rat.cast_intCast, Rat.cast_neg, Int.cast_neg] using congrArg (fun z : ℚ => (z : ℚ_[p])) hq
  change (y : ZMod (p^n))*PadicInt.toZModPow n (cuspLift P) = -(x : ZMod (p^n))
  simpa only [map_mul, _root_.map_neg, map_intCast, Int.cast_neg] using congrArg (PadicInt.toZModPow n) hi

private theorem cusp_y_unit (hn : 0 < n) {D x y : ℤ} (hDp : (p : ℤ)^n ∣ D^2)
    (hxu : ¬ (p : ℤ) ∣ x) (hy : y^2=x^3-D^2*x) : ¬ (p : ℤ) ∣ y := by
  have hdp := (dvd_pow_self (p : ℤ) hn.ne').trans hDp
  have hd0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (D^2) p).mpr hdp
  have hx0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hxu
  have he := congrArg (fun z : ℤ => (z : ZMod p)) hy
  simp only [Int.cast_sub, Int.cast_mul] at he
  rw [hd0, zero_mul, sub_zero, Int.cast_pow, Int.cast_pow] at he
  intro hydiv
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd y p).mpr hydiv, zero_pow (by decide : 2 ≠ 0)] at he
  exact (pow_ne_zero 3 hx0) he.symm

omit [Fact p.Prime] in
private theorem unit_ordinate_of_oriented {y y₀ : ℤ} (hy₀ : ¬ (p : ℤ) ∣ y₀)
    (hori : (p : ℤ) ∣ y-y₀) : ¬ (p : ℤ) ∣ y := by
  intro hy
  apply hy₀
  simpa only [sub_sub_cancel] using dvd_sub hy hori

private theorem coprime_prime_of_unit {x : ℤ} (hx : ¬ (p : ℤ) ∣ x) : IsCoprime (p : ℤ) x := by
  rw [Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast,
    (Fact.out : p.Prime).coprime_iff_not_dvd, ← Int.natCast_dvd]
  exact hx

/-- At every common cusp modulus, the sum of coefficients in an oriented affine
relation is divisible by the modulus. The center abscissa is a unit. -/
theorem cusp_coefficient_sum_dvd (hp : 2 < p) (hn : 0 < n) {D m S ym yp y₀ : ℤ}
    (hD : D ≠ 0) (hDp : (p : ℤ)^n ∣ D^2) (hSp : (p : ℤ)^n ∣ S) (hmu : ¬ (p : ℤ) ∣ m)
    (hm : (p : ℤ) ∣ ym-y₀) (hpp : (p : ℤ) ∣ yp-y₀)
    (hym : ym^2=(m+(-S))^3-D^2*(m+(-S))) (hyp : yp^2=(m+S)^3-D^2*(m+S))
    (hy₀ : y₀^2=m^3-D^2*m) {a b c : ℤ}
    (hrel : a • intPoint hD hym + b • intPoint hD hy₀ + c • intPoint hD hyp = 0) :
    (p : ℤ)^n ∣ a+b+c := by
  have hy₀u := cusp_y_unit hn hDp hmu hy₀
  have hymu := unit_ordinate_of_oriented hy₀u hm
  have hypu := unit_ordinate_of_oriented hy₀u hpp
  let G := cuspSubgroup p hn hDp
  let Pm : G := ⟨_, physical_mem_cusp_chart hD hymu hym⟩
  let P₀ : G := ⟨_, physical_mem_cusp_chart hD hy₀u hy₀⟩
  let Pp : G := ⟨_, physical_mem_cusp_chart hD hypu hyp⟩
  let f := cuspParameterMod hn hDp
  have hr : a • Pm+b • P₀+c • Pp = 0 := by
    apply Subtype.ext
    simpa only [AddSubgroup.coe_add, AddSubgroup.coe_zsmul, ZeroMemClass.coe_zero] using hrel
  let F := ZMod (p^n)
  have hs : (a : F)*f Pm+(b : F)*f P₀+(c : F)*f Pp = 0 := by
    simpa only [map_add, map_zsmul, _root_.map_zero, zsmul_eq_mul] using congrArg f hr
  have hSp' : (p : ℤ)^n ∣ -S := Int.dvd_neg.mpr hSp
  have hsm := oriented_ordinate_dvd hp hy₀u hm hSp' hym hy₀
  have hsp := oriented_ordinate_dvd hp hy₀u hpp hSp hyp hy₀
  have hymod : (y₀ : F) = ym := (ZMod.intCast_eq_intCast_iff_dvd_sub y₀ ym (p^n)).mpr (by simpa using hsm)
  have hypmod : (y₀ : F) = yp := (ZMod.intCast_eq_intCast_iff_dvd_sub y₀ yp (p^n)).mpr (by simpa using hsp)
  have hS0 : (S : F) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd S (p^n)).mpr (by simpa using hSp)
  have hPm : (y₀ : F)*f Pm = -(m : F) := by
    rw [hymod]
    simpa [Pm, f, hS0] using physical_cuspParameterMod_mul_y hn hD hDp hymu hym
  have hP₀ : (y₀ : F)*f P₀ = -(m : F) := physical_cuspParameterMod_mul_y hn hD hDp hy₀u hy₀
  have hPp : (y₀ : F)*f Pp = -(m : F) := by
    rw [hypmod]
    simpa [Pp, f, hS0] using physical_cuspParameterMod_mul_y hn hD hDp hypu hyp
  have hcast : (((a+b+c)*m : ℤ) : F) = 0 := by
    change (((a+b+c)*m : ℤ) : ZMod (p^n)) = 0
    rw [Int.cast_mul, Int.cast_add, Int.cast_add]
    linear_combination (a : F)*hPm + (b : F)*hP₀ + (c : F)*hPp - (y₀ : F)*hs
  have hdvd : (p : ℤ)^n ∣ (a+b+c)*m := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd ((a+b+c)*m) (p^n)).mp hcast
  exact (coprime_prime_of_unit hmu).pow_left.dvd_of_dvd_mul_right hdvd

/-- The full common-prime cusp modulus is `p^min(v_p(S), 2 v_p(D))`. -/
theorem physical_cusp_coefficient_sum_dvd (hp : 2 < p) {D m S ym yp y₀ : ℤ}
    (hD : D ≠ 0) (hS : S ≠ 0) (hpD : (p : ℤ) ∣ D) (hpS : (p : ℤ) ∣ S) (hmu : ¬ (p : ℤ) ∣ m)
    (hm : (p : ℤ) ∣ ym-y₀) (hpp : (p : ℤ) ∣ yp-y₀)
    (hym : ym^2=(m+(-S))^3-D^2*(m+(-S))) (hyp : yp^2=(m+S)^3-D^2*(m+S))
    (hy₀ : y₀^2=m^3-D^2*m) {a b c : ℤ}
    (hrel : a • intPoint hD hym + b • intPoint hD hy₀ + c • intPoint hD hyp = 0) :
    (p : ℤ)^(min (padicValInt p S) (2*padicValInt p D)) ∣ a+b+c := by
  let n := min (padicValInt p S) (2*padicValInt p D)
  have hs : 1 ≤ padicValInt p S := ((padicValInt_dvd_iff 1 S).mp (by simpa using hpS)).resolve_left hS
  have hd : 1 ≤ padicValInt p D := ((padicValInt_dvd_iff 1 D).mp (by simpa using hpD)).resolve_left hD
  have hn : 0 < n := Nat.lt_min.mpr ⟨by omega, by omega⟩
  have hDp : (p : ℤ)^(2*padicValInt p D) ∣ D^2 := by
    rw [Nat.mul_comm 2 (padicValInt p D), pow_mul]
    exact pow_dvd_pow_of_dvd (padicValInt_dvd D) 2
  exact cusp_coefficient_sum_dvd hp hn hD
    ((pow_dvd_pow _ (Nat.min_le_right ..)).trans hDp)
    ((pow_dvd_pow _ (Nat.min_le_left ..)).trans (padicValInt_dvd S)) hmu hm hpp hym hyp hy₀ hrel

/-- A relation annihilated by an integer prime to `p` gives the same constraint. -/
theorem physical_cusp_coefficient_sum_dvd_of_killed (hp : 2 < p) {D m S ym yp y₀ : ℤ}
    (hD : D ≠ 0) (hS : S ≠ 0) (hpD : (p : ℤ) ∣ D) (hpS : (p : ℤ) ∣ S) (hmu : ¬ (p : ℤ) ∣ m)
    (hm : (p : ℤ) ∣ ym-y₀) (hpp : (p : ℤ) ∣ yp-y₀)
    (hym : ym^2=(m+(-S))^3-D^2*(m+(-S))) (hyp : yp^2=(m+S)^3-D^2*(m+S))
    (hy₀ : y₀^2=m^3-D^2*m) {a b c k : ℤ} (hk : ¬ (p : ℤ) ∣ k)
    (hkill : k • (a • intPoint hD hym + b • intPoint hD hy₀ + c • intPoint hD hyp) = 0) :
    (p : ℤ)^(min (padicValInt p S) (2*padicValInt p D)) ∣ a+b+c := by
  have hrel : (k*a) • intPoint hD hym + (k*b) • intPoint hD hy₀ + (k*c) • intPoint hD hyp = 0 := by
    simpa only [zsmul_add, mul_smul] using hkill
  have hdiv := physical_cusp_coefficient_sum_dvd hp hD hS hpD hpS hmu hm hpp hym hyp hy₀ hrel
  apply (coprime_prime_of_unit hk).pow_left.dvd_of_dvd_mul_left
  simpa only [mul_add] using hdiv

#print axioms cusp_chart_equation
#print axioms cusp_chart_add
#print axioms cuspParameterMod
#print axioms physical_cuspParameterMod_mul_y
#print axioms cusp_coefficient_sum_dvd
#print axioms physical_cusp_coefficient_sum_dvd
#print axioms physical_cusp_coefficient_sum_dvd_of_killed

end MagicSquareAxisRankPhysicalSecant
