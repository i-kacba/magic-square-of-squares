import MagicSquareResearch.Edge01AbelDiskRelation
import Mathlib.RingTheory.Etale.Kaehler

/-! The exact logarithmic derivatives of the rational principal function. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open KaehlerDifferential
open scoped PowerSeries nonZeroDivisors
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "F" => DiskField43

section Localization
variable {R S B : Type*} [CommRing R] [CommRing S] [CommRing B] [Algebra S B]
  [Algebra R S] [Algebra R B] [IsScalarTower R S B]
  (M : Submonoid S) [IsLocalization M B]

private def extendDerivative (d : Derivation R S S) : Derivation R B B := by
  letI := Algebra.FormallyEtale.of_isLocalization (Rₘ:=B) M
  let L := (Algebra.linearMap S B).comp d.liftKaehlerDifferential
  let f := (L.liftBaseChange B).comp
    (tensorKaehlerEquivOfFormallyEtale R S B).symm.toLinearMap
  exact f.compDer (D R B)

private theorem extendDerivative_apply (d : Derivation R S S) (x : S) :
    extendDerivative (B:=B) M d (algebraMap S B x)=algebraMap S B (d x) := by
  let _ := Algebra.FormallyEtale.of_isLocalization (Rₘ:=B) M
  simp [extendDerivative,LinearMap.coe_comp,Function.comp_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearMap.liftBaseChange_tmul,
    Derivation.liftKaehlerDifferential_comp_D]

end Localization

def diskDerivative43 : Derivation O BoundedDisk43 BoundedDisk43 :=
  extendDerivative (Submonoid.powers uniformizer43) (PowerSeries.derivative O)

def fieldDerivative43 : Derivation O F F := extendDerivative BoundedDisk43⁰ diskDerivative43

theorem diskDerivative43_series (g : Series) :
    diskDerivative43 (includeSeries43 g)=includeSeries43 (PowerSeries.derivative O g) :=
  extendDerivative_apply _ _ _

theorem fieldDerivative43_disk (u : BoundedDisk43) :
    fieldDerivative43 (diskFrac43 u)=diskFrac43 (diskDerivative43 u) :=
  extendDerivative_apply _ _ _

def logDerivative43 (g : F) : F := fieldDerivative43 g/g

private theorem pole_ne_zero (q : O) : diskFrac43 (diskFactor43 q)≠0 := by
  simpa only [map_zero] using
    (IsFractionRing.injective BoundedDisk43 F).ne (diskFactor43_ne_zero q)

private theorem derivative_factor (q : O) : fieldDerivative43 (diskFrac43 (diskFactor43 q))=1 := by
  rw [fieldDerivative43_disk,diskFactor43,diskDerivative43_series]
  simp [includeSeries43]

private theorem logarithm_mul {x y : F} (hx : x≠0) (hy : y≠0) :
    logDerivative43 (x*y)=logDerivative43 x+logDerivative43 y := by
  unfold logDerivative43
  rw [fieldDerivative43.leibniz,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

private theorem logarithm_div {x y : F} (hx : x≠0) (hy : y≠0) :
    logDerivative43 (x/y)=logDerivative43 x-logDerivative43 y := by
  unfold logDerivative43
  rw [fieldDerivative43.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

private theorem logarithm_power (q : O) (m : ℤ) :
    logDerivative43 ((diskFrac43 (diskFactor43 q))^m)=(m:F)/diskFrac43 (diskFactor43 q) := by
  have H := pole_ne_zero q
  unfold logDerivative43
  rw [fieldDerivative43.leibniz_zpow,derivative_factor,zpow_sub₀ H,
    zpow_one,smul_eq_mul,mul_one,zsmul_eq_mul]
  field_simp

private def polePair (m : ℤ) (q r : O) : F :=
  (diskFrac43 (diskFactor43 q))^m/(diskFrac43 (diskFactor43 r))^m

private theorem polePair_ne_zero (m : ℤ) (q r : O) : polePair m q r≠0 :=
  div_ne_zero (zpow_ne_zero _ (pole_ne_zero q)) (zpow_ne_zero _ (pole_ne_zero r))

private theorem logarithm_pair (m : ℤ) (q r : O) :
    logDerivative43 (polePair m q r) =
      (m:F)/diskFrac43 (diskFactor43 q)-(m:F)/diskFrac43 (diskFactor43 r) := by
  unfold polePair
  rw [logarithm_div (zpow_ne_zero _ (pole_ne_zero q)) (zpow_ne_zero _ (pole_ne_zero r)),
    logarithm_power,logarithm_power]

private theorem logarithm_unit (u : BoundedDisk43ˣ) :
    logDerivative43 (diskFrac43 (u:BoundedDisk43)) =
      diskFrac43 (diskDerivative43 (u:BoundedDisk43)*(↑u⁻¹:BoundedDisk43)) := by
  have hn := (u.isUnit.map diskFrac43).ne_zero
  have inv : diskFrac43 (↑u⁻¹:BoundedDisk43)=(diskFrac43 (u:BoundedDisk43))⁻¹ := by
    apply mul_left_cancel₀ hn
    rw [mul_inv_cancel₀ hn,←map_mul,Units.mul_inv,map_one]
  rw [logDerivative43,fieldDerivative43_disk,map_mul,inv,div_eq_mul_inv]

/-- The polar parts are obtained on both actual charts from one rational
numerator and denominator of the principal function. -/
theorem ExactAnchor43.principal_log_derivatives (A : ExactAnchor43)
    {x y : ℚ} (h : y^2=(Edge01SquareDisk.curvePolynomial ℚ).eval x) (yn : y≠0)
    {r s : O} (rx : (r:ℚ_[43])=(x:ℚ_[43])) (sy : (s:ℚ_[43])=(y:ℚ_[43]))
    (rr : reduce43 r=1) (rs : reduce43 s=3) {m k : ℤ} {f : FunctionFieldˣ}
    (rel : A.ideal^k*toPrincipalIdeal Affine FunctionField f=(diskIdeal h yn)^m) :
    ∃ (z : Affine) (U V : BoundedDisk43),
      let d := A.denominator x m k
      let S := A.ordinary.finiteDisk
      let W := A.branch.finiteDisk
      (f:FunctionField)=algebraMap Affine FunctionField z/algebraMap Affine FunctionField d ∧
      logDerivative43 (diskFrac43 (S.restrict z)/diskFrac43 (S.restrict d)) =
        diskFrac43 U+((m:F)/diskFrac43 (diskFactor43 (r-1))-(m:F)/diskFrac43 (diskFactor43 0))+
          ((k:F)/diskFrac43 (diskFactor43 0)-(k:F)/diskFrac43 (diskFactor43 (A.x-1))) ∧
      logDerivative43 (diskFrac43 (W.restrict z)/diskFrac43 (W.restrict d)) =
        diskFrac43 V+((k:F)/diskFrac43 (diskFactor43 0)-(k:F)/diskFrac43 (diskFactor43 A.w)) := by
  obtain ⟨z,u,v,repr,ord,ram⟩ := A.principal_factors h yn rx sy rr rs rel
  refine ⟨z,diskDerivative43 (u:BoundedDisk43)*(↑u⁻¹:BoundedDisk43),
    diskDerivative43 (v:BoundedDisk43)*(↑v⁻¹:BoundedDisk43),repr,?_,?_⟩
  · have u₀ := (u.isUnit.map diskFrac43).ne_zero
    have e₀ := polePair_ne_zero k 0 (A.x-1)
    have e₁ := polePair_ne_zero m (r-1) 0
    rw [ord]
    change logDerivative43 (diskFrac43 (u:BoundedDisk43)*polePair k 0 (A.x-1)*polePair m (r-1) 0)=_
    rw [logarithm_mul (mul_ne_zero u₀ e₀) e₁,logarithm_mul u₀ e₀,logarithm_unit,
      logarithm_pair,logarithm_pair]
    ring
  · have u₀ := (v.isUnit.map diskFrac43).ne_zero
    have e₀ := polePair_ne_zero k 0 A.w
    rw [ram]
    change logDerivative43 (diskFrac43 (v:BoundedDisk43)*polePair k 0 A.w)=_
    rw [logarithm_mul u₀ e₀,logarithm_unit,logarithm_pair]

#print axioms ExactAnchor43.principal_log_derivatives

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel
