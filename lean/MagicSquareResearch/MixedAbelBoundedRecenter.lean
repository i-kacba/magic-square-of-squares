import MagicSquareResearch.MixedAbelPolarCoefficients
import MagicSquareResearch.MixedAbelRecenter

/-! The boundary residue at a single pole with any bounded disk numerator. -/
namespace MagicSquareCenter.MixedAbelPolar
open MixedAbelDiskDivisor MixedAbelDiskPole
open scoped PowerSeries LaurentSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]

def centeredSeries (q : O) (hq : ‖q‖<1) : Disk →+* K⟦X⟧ :=
  IsLocalization.Away.lift uniformizer
    (g:=(PowerSeries.map PadicInt.Coe.ringHom).comp (shift q hq).toRingHom) (by
      change IsUnit ((PowerSeries.map PadicInt.Coe.ringHom) ((shift q hq) (PowerSeries.C (7:O))))
      rw [show (shift q hq) (PowerSeries.C (7:O))=PowerSeries.C (7:O) from (shift q hq).commutes _,
        PowerSeries.map_C,map_ofNat]
      exact IsUnit.map PowerSeries.C (isUnit_iff_ne_zero.mpr (by norm_num : (7:K)≠0)))

theorem centeredSeries_apply (q : O) (hq : ‖q‖<1) (g : Series) :
    centeredSeries q hq (includeSeries g)=((shift q hq) g).map PadicInt.Coe.ringHom :=
  IsLocalization.Away.lift_eq _ _ _

private theorem clear_scalar (e : ℕ) {p g : K⟦X⟧} (h : p*(7:K⟦X⟧)^e=g) (n : ℕ) :
    p.coeff n*(7:K)^e=g.coeff n := by
  rw [show (7:K⟦X⟧)=PowerSeries.C (7:K) from (map_ofNat PowerSeries.C 7).symm, ←map_pow] at h
  simpa only [PowerSeries.coeff_mul_C] using congrArg (PowerSeries.coeff (R:=K) n) h

/-- Bounded denominators from O[[z]][1/7] can be cleared before taking
the annular residue and before recentering at the pole. -/
theorem outerResidue_bounded (q : O) (hq : ‖q‖<1) (b : Disk) (d : ℕ) :
    outerResidue (fun n => (regularSeries b).coeff n) (q:K) d =
      (centeredSeries q hq b).coeff d := by
  obtain ⟨e,g,hg⟩ := IsLocalization.Away.surj uniformizer b
  change b*(includeSeries uniformizer)^e=includeSeries g at hg
  have H := congrArg regularSeries hg
  simp only [map_mul,map_pow,regularSeries_apply,MixedAbelDiskDivisor.uniformizer,map_ofNat] at H
  have G := congrArg (centeredSeries q hq) hg
  have center : centeredSeries q hq (includeSeries uniformizer)=7 := by
    rw [centeredSeries_apply]
    change (PowerSeries.map PadicInt.Coe.ringHom) ((shift q hq) (PowerSeries.C (7:O)))=7
    rw [show (shift q hq) (PowerSeries.C (7:O))=PowerSeries.C (7:O) from (shift q hq).commutes _,
      PowerSeries.map_C,map_ofNat,map_ofNat]
  rw [map_mul,map_pow,center,centeredSeries_apply] at G
  have compare := residue_eq_centered q hq g d
  apply mul_right_cancel₀ (pow_ne_zero e (by norm_num : (7:K)≠0))
  rw [show (centeredSeries q hq b).coeff d*(7:K)^e=((shift q hq g).coeff d:K) from
    (clear_scalar e G d).trans (PowerSeries.coeff_map ..)]
  rw [←compare]
  unfold outerResidue
  rw [←tsum_mul_right]
  apply tsum_congr
  intro n
  have c := clear_scalar e H (d+n)
  rw [PowerSeries.coeff_map] at c
  rw [mul_right_comm,c]
  rfl

theorem meromorphic_residue_bounded (q : O) (hq : ‖q‖<1) (b : Disk) (d : ℕ) :
    ((HahnSeries.ofPowerSeries ℤ K (centeredSeries q hq b))*
      HahnSeries.single (-((d:ℤ)+1)) (1:K)).coeff (-1)=
      outerResidue (fun n => (regularSeries b).coeff n) (q:K) d := by
  rw [outerResidue_bounded q hq b d,HahnSeries.coeff_mul_single,mul_one,
    show (-1:ℤ)-(-((d:ℤ)+1))=(d:ℤ) by omega,HahnSeries.ofPowerSeries_apply_coeff]

#print axioms meromorphic_residue_bounded
end
end MagicSquareCenter.MixedAbelPolar
