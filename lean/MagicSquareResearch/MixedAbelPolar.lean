import MagicSquareResearch.MixedAbelDiskDivisorFactor
import Mathlib.RingTheory.Etale.Kaehler

/-! The logarithmic derivative on the fraction field of the bounded disk ring. -/
namespace MagicSquareCenter.MixedAbelPolar
open MixedAbelDiskDivisor KaehlerDifferential
open scoped PowerSeries nonZeroDivisors
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "F" => FunctionField

section Localization
variable {R S B : Type*} [CommRing R] [CommRing S] [CommRing B] [Algebra S B]
  [Algebra R S] [Algebra R B] [IsScalarTower R S B]
  (M : Submonoid S) [IsLocalization M B]

private def extendDerivative (D₀ : Derivation R S S) : Derivation R B B := by
  letI := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) M
  let L := (Algebra.linearMap S B).comp D₀.liftKaehlerDifferential
  let f := (L.liftBaseChange B).comp
    (tensorKaehlerEquivOfFormallyEtale R S B).symm.toLinearMap
  exact f.compDer (D R B)

private theorem extendDerivative_apply (D₀ : Derivation R S S) (x : S) :
    extendDerivative (B:=B) M D₀ (algebraMap S B x)=algebraMap S B (D₀ x) := by
  let _ := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) M
  simp [extendDerivative,LinearMap.coe_comp,Function.comp_apply,
    tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,LinearMap.liftBaseChange_tmul,
    Derivation.liftKaehlerDifferential_comp_D]

end Localization

def diskDerivative : Derivation O Disk Disk :=
  extendDerivative (Submonoid.powers uniformizer) (PowerSeries.derivative O)

def fieldDerivative : Derivation O F F := extendDerivative Disk⁰ diskDerivative

theorem diskDerivative_series (g : Series) :
    diskDerivative (includeSeries g)=includeSeries (PowerSeries.derivative O g) :=
  extendDerivative_apply _ _ _

theorem fieldDerivative_disk (u : Disk) : fieldDerivative (frac u)=frac (diskDerivative u) :=
  extendDerivative_apply _ _ _

theorem diskDerivative_scalar (s : ℚ_[7]) : diskDerivative (scalar s)=0 := by
  obtain ⟨⟨a,b⟩,E⟩ := IsLocalization.surj (nonZeroDivisors O) s
  change s*(b.val:ℚ_[7])=(a:ℚ_[7]) at E
  have H := congrArg scalar E
  simp only [map_mul,scalar_integral] at H
  have J := congrArg diskDerivative H
  simp only [diskDerivative.leibniz,diskDerivative_series,PowerSeries.derivative_C,map_zero,
    smul_eq_mul,mul_zero,zero_add] at J
  have nz : includeSeries (PowerSeries.C b.val)≠0 := by
    apply (map_ne_zero_iff includeSeries includeSeries_injective).mpr
    exact (map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr
      (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
  exact (mul_eq_zero.mp J).resolve_left nz

theorem normalized_logarithmic_derivative (f : F) (s : ℚ_[7]ˣ) :
    fieldDerivative (f/frac (scalar s))/(f/frac (scalar s))=fieldDerivative f/f := by
  have nz : frac (scalar (s:ℚ_[7]))≠0 :=
    ((s.isUnit.map scalar).map (algebraMap Disk F)).ne_zero
  have hc : fieldDerivative (frac (scalar s))=0 := by rw [fieldDerivative_disk,diskDerivative_scalar]; exact map_zero _
  rw [fieldDerivative.leibniz_div_const _ _ hc,smul_eq_mul]
  by_cases z : f=0
  · simp [z]
  · field_simp

private theorem factor_field_ne_zero (q : O) : frac (factor q) ≠ 0 :=
  by simpa only [frac,map_zero] using (IsFractionRing.injective Disk F).ne (factor_ne_zero q)

theorem fieldDerivative_factor (q : O) : fieldDerivative (frac (factor q))=1 := by
  rw [fieldDerivative_disk,factor,diskDerivative_series]
  simp [includeSeries,frac]

private theorem ratio_mul (x y : F) (hx : x≠0) (hy : y≠0) :
    fieldDerivative (x*y)/(x*y)=fieldDerivative x/x+fieldDerivative y/y := by
  rw [fieldDerivative.leibniz,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

private theorem ratio_div (x y : F) (hx : x≠0) (hy : y≠0) :
    fieldDerivative (x/y)/(x/y)=fieldDerivative x/x-fieldDerivative y/y := by
  rw [fieldDerivative.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

private theorem ratio_power (q : O) (m : ℤ) :
    fieldDerivative ((frac (factor q))^m)/((frac (factor q))^m)=(m:F)/frac (factor q) := by
  have H := factor_field_ne_zero q
  rw [fieldDerivative.leibniz_zpow,fieldDerivative_factor,zpow_sub₀ H,
    zpow_one,smul_eq_mul,mul_one,zsmul_eq_mul]
  field_simp

/-- The non-polar term of df/f lies in the disk ring, even if its bounded
unit factor uses a power of seven in the denominator. -/
theorem logarithmic_derivative_of_factorization (f : F) (u : Diskˣ) (q : O) (m : ℤ)
    (fac : f=frac (u:Disk)*((frac (factor q))^m/(frac (factor 0))^m)) :
    fieldDerivative f/f = frac (diskDerivative (u:Disk)*(↑u⁻¹:Disk)) +
      ((m:F)/frac (factor q)-(m:F)/frac (factor 0)) := by
  have hu : frac (u:Disk)≠0 := (u.isUnit.map (algebraMap Disk F)).ne_zero
  have hq := zpow_ne_zero m (factor_field_ne_zero q)
  have hz := zpow_ne_zero m (factor_field_ne_zero 0)
  rw [fac,ratio_mul _ _ hu (div_ne_zero hq hz),ratio_div _ _ hq hz,
    ratio_power,ratio_power,fieldDerivative_disk]
  have inv : frac (↑u⁻¹:Disk)=(frac (u:Disk))⁻¹ := by
    apply mul_left_cancel₀ hu
    rw [mul_inv_cancel₀ hu]
    change algebraMap Disk F (u:Disk)*algebraMap Disk F (↑u⁻¹:Disk)=1
    rw [←map_mul,Units.mul_inv,map_one]
  simp only [frac,map_mul] at inv ⊢
  rw [inv,div_eq_mul_inv]

#print axioms logarithmic_derivative_of_factorization
#print axioms normalized_logarithmic_derivative
#print axioms diskDerivative_series
end
end MagicSquareCenter.MixedAbelPolar
