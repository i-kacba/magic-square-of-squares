import MagicSquareResearch.MixedAbelCenteredFunction
import MagicSquareResearch.MixedAbelGlobalResidue

/-! Local regularity at every other point of a single-pole disk. -/
namespace MagicSquareCenter.MixedAbelPolar
open MixedAbelDiskDivisor MixedAbelDiskPole
open scoped PowerSeries LaurentSeries PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FunctionField
local notation "L" => K⸨X⸩
local instance : IsLinearTopology O O := MixedChabautyDisk.linearTopologySeven

theorem centeredSeries_factor (p : O) (hp : ‖p‖<1) (a : O) :
    centeredSeries p hp (factor a)=PowerSeries.X+PowerSeries.C ((p:K)-(a:K)) := by
  rw [factor,centeredSeries_apply,map_sub]
  have x : shift p hp PowerSeries.X=PowerSeries.X+PowerSeries.C p := by
    have H := shift_parameter p hp
    rw [map_sub,show shift p hp (PowerSeries.C p)=PowerSeries.C p from (shift p hp).commutes _] at H
    exact sub_eq_iff_eq_add.mp H
  rw [x,show shift p hp (PowerSeries.C a)=PowerSeries.C a from (shift p hp).commutes _]
  simp only [map_sub,map_add,PowerSeries.map_X,PowerSeries.map_C,←add_sub_assoc]
  rfl

/-- At every other point of the same disk the denominator is a unit in the
centered power series ring, so the differential contributes no residue. -/
theorem localExpansion_regular_away (p : O) (hp : ‖p‖<1) (a : O) (diff : p≠a)
    (b : Disk) (d : ℕ) :
    (localExpansion p hp (frac b/(frac (factor a))^d)).coeff (-1)=0 := by
  let c := centeredSeries p hp (factor a)
  have hc : IsUnit c := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [isUnit_iff_ne_zero]
    have hn : (p:K)≠(a:K) := fun h => diff (Subtype.ext h)
    simpa [c,centeredSeries_factor] using sub_ne_zero.mpr hn
  let w := centeredSeries p hp b * ((↑hc.unit⁻¹ : K⟦X⟧)^d)
  have E : localExpansion p hp (frac b/(frac (factor a))^d) = HahnSeries.ofPowerSeries ℤ K w := by
    rw [map_div₀,map_pow,localExpansion_disk,localExpansion_disk]
    change _ /(HahnSeries.ofPowerSeries ℤ K c)^d=_
    have nz : HahnSeries.ofPowerSeries ℤ K c≠0 := (hc.map _).ne_zero
    apply (div_eq_iff (pow_ne_zero d nz)).mpr
    have C : (↑hc.unit⁻¹ : K⟦X⟧)*c=1 :=
      (congrArg (fun z : K⟦X⟧ => (↑hc.unit⁻¹ : K⟦X⟧)*z) hc.unit_spec.symm).trans hc.unit.inv_mul
    rw [←map_pow,←map_mul]
    apply congrArg (HahnSeries.ofPowerSeries ℤ K)
    dsimp only [w]
    rw [mul_assoc,←mul_pow,C,one_pow,mul_one]
  rw [E]
  exact MixedAbelGlobalResidue.ps_coeff_neg _ (by decide)

#print axioms localExpansion_regular_away
end
end MagicSquareCenter.MixedAbelPolar
