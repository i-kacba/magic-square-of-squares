import MagicSquareResearch.MixedAbelBoundedRecenter

/-! Expansion of the disk function field in the local parameter z-q. -/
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

theorem shift_injective (q : O) (hq : ‖q‖<1) : Function.Injective (shift q hq) := by
  let hn : ‖-q‖<1 := by rwa [norm_neg]
  let e := (shift (-q) hn).comp (shift q hq)
  have xc (b : O) (small : ‖b‖<1) :
      shift b small PowerSeries.X=PowerSeries.X+PowerSeries.C b := by
    have H := shift_parameter b small
    rw [map_sub,show shift b small (PowerSeries.C b)=PowerSeries.C b from (shift b small).commutes b] at H
    exact sub_eq_iff_eq_add.mp H
  have E : e PowerSeries.X = (AlgHom.id O Series) PowerSeries.X := by
    simp [e,xc,show ∀ x : O, shift (-q) hn (PowerSeries.C x)=PowerSeries.C x from (shift (-q) hn).commutes,
      add_assoc]
  have cont (b : O) (small : ‖b‖<1) : Continuous (shift b small) := PowerSeries.continuous_aeval _
  have ce : Continuous e := (cont _ hn).comp (cont _ hq)
  have ci : Continuous (AlgHom.id O Series) := continuous_id
  have eq : e=AlgHom.id O Series := by
    rw [←PowerSeries.aeval_unique ce,←PowerSeries.aeval_unique ci]
    congr 1
  intro x y H
  have Z := congrArg (shift (-q) hn) H
  change e x=e y at Z
  rwa [eq] at Z

theorem centered_injective (q : O) (hq : ‖q‖<1) : Function.Injective (centeredSeries q hq) := by
  apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers uniformizer) _).mpr
  intro x y
  change includeSeries x=includeSeries y ↔
    centeredSeries q hq (includeSeries x)=centeredSeries q hq (includeSeries y)
  rw [centeredSeries_apply,centeredSeries_apply]
  have cast : Function.Injective (PadicInt.Coe.ringHom (p:=7)) := fun a b E => Subtype.ext E
  rw [includeSeries_injective.eq_iff,(PowerSeries.map_injective _ cast).eq_iff,(shift_injective q hq).eq_iff]

def localExpansion (q : O) (hq : ‖q‖<1) : F →+* L :=
  IsFractionRing.lift (g:=(HahnSeries.ofPowerSeries ℤ K).comp (centeredSeries q hq))
    (HahnSeries.ofPowerSeries_injective.comp (centered_injective q hq))

theorem localExpansion_disk (q : O) (hq : ‖q‖<1) (b : Disk) :
    localExpansion q hq (frac b) = HahnSeries.ofPowerSeries ℤ K (centeredSeries q hq b) :=
  IsFractionRing.lift_algebraMap _ _

theorem localExpansion_factor (q : O) (hq : ‖q‖<1) :
    localExpansion q hq (frac (factor q))=HahnSeries.single (1:ℤ) (1:K) := by
  rw [localExpansion_disk,factor,centeredSeries_apply,shift_parameter,PowerSeries.map_X,HahnSeries.ofPowerSeries_X]

/-- The residue is taken after applying the field homomorphism to the
function itself, so it is independent of the chosen numerator. -/
theorem localExpansion_residue (q : O) (hq : ‖q‖<1) (v : F) (b : Disk) (d : ℕ)
    (eq : v=frac b/(frac (factor q))^(d+1)) :
    (localExpansion q hq v).coeff (-1)=outerResidue (fun n => (regularSeries b).coeff n) (q:K) d := by
  rw [eq,map_div₀,map_pow,localExpansion_disk,localExpansion_factor,div_eq_mul_inv]
  rw [HahnSeries.single_pow,HahnSeries.inv_single]
  simpa only [one_pow,inv_one,nsmul_eq_mul,mul_one,Nat.cast_add,Nat.cast_one] using
    meromorphic_residue_bounded q hq b d

#print axioms shift_injective
#print axioms localExpansion_residue
end
end MagicSquareCenter.MixedAbelPolar
