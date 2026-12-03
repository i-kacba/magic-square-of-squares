import MagicSquareResearch.MixedAbelDiskPole
import Mathlib.RingTheory.LaurentSeries
import MagicSquareResearch.MixedChabautyDiskEvaluation
import Mathlib.RingTheory.MvPowerSeries.LinearTopology

/-! Recenter a bounded seven-adic analytic numerator at a point of its disk.
The algebra homomorphism sends the local equation z-q of the pole to X. -/
namespace MagicSquareCenter.MixedAbelDiskPole
open Filter Topology
open scoped PowerSeries PowerSeries.WithPiTopology MvPowerSeries.WithPiTopology
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "Z" => (PowerSeries.X : O⟦X⟧)
local instance : IsLinearTopology O O := MixedChabautyDisk.linearTopologySeven

private theorem can_shift (q : O) (hq : ‖q‖<1) :
    PowerSeries.HasEval (Z+PowerSeries.C q) :=
  PowerSeries.HasEval.X.add ((show PowerSeries.HasEval q from
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).map (PowerSeries.WithPiTopology.continuous_C (R:=O)))

def shift (q : O) (hq : ‖q‖<1) : O⟦X⟧ →ₐ[O] O⟦X⟧ :=
  PowerSeries.aeval (can_shift q hq)

theorem shift_parameter (q : O) (hq : ‖q‖<1) :
    shift q hq (Z-PowerSeries.C q)=Z := by
  rw [map_sub]
  have x : shift q hq Z=Z+PowerSeries.C q := by
    simpa only [shift,Polynomial.coe_X,Polynomial.aeval_X] using
      PowerSeries.aeval_coe (can_shift q hq) (Polynomial.X : Polynomial O)
  have c : shift q hq (PowerSeries.C q)=PowerSeries.C q := (shift q hq).commutes q
  rw [x,c,add_sub_cancel_right]

private theorem shifted_power (q : O) (i d : ℕ) :
    ((Z+PowerSeries.C q)^i).coeff d=q^(i-d)*(i.choose d : O) := by
  simpa only [←Polynomial.coe_X,←Polynomial.coe_C,←Polynomial.coe_add,←Polynomial.coe_pow,
    Polynomial.coeff_coe] using (Polynomial.coeff_X_add_C_pow q i d)

/-- For an integral disk numerator the annular residue at a pole of order
d+1 equals its actual d-th coefficient in the centered local parameter. -/
theorem residue_eq_centered (q : O) (hq : ‖q‖<1) (f : O⟦X⟧) (d : ℕ) :
    outerResidue (fun n => (f.coeff n : K)) q d = ((shift q hq f).coeff d : K) := by
  let term (i : ℕ) : O := f.coeff i * (q^(i-d)*(i.choose d : O))
  have hs := (PowerSeries.hasSum_aeval (can_shift q hq) f).map
    (PowerSeries.coeff (R:=O) d).toAddMonoidHom (PowerSeries.WithPiTopology.continuous_coeff O d)
  change HasSum (fun i : ℕ => PowerSeries.coeff d (f.coeff i • (Z+PowerSeries.C q)^i))
    ((shift q hq f).coeff d) at hs
  have full : HasSum term ((shift q hq f).coeff d) := by
    simpa only [term,PowerSeries.coeff_smul,smul_eq_mul,shifted_power] using hs
  have low : (∑ i ∈ Finset.range d,term i)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [term,Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
  have tail := (hasSum_nat_add_iff' (f:=term) d).mpr full
  rw [low,sub_zero] at tail
  have cont : Continuous (PadicInt.Coe.ringHom (p:=7)) := continuous_subtype_val
  have mapped := tail.map PadicInt.Coe.ringHom.toAddMonoidHom cont
  change HasSum (fun n : ℕ => (term (n+d) : K)) ((PowerSeries.coeff d (shift q hq f) : O):K) at mapped
  apply HasSum.tsum_eq
  simpa only [term,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast,
    Nat.add_sub_cancel,outerPole_coeff,Nat.add_comm d] using mapped

open scoped LaurentSeries in
/-- The coefficient of degree -1 of the centered meromorphic differential
equals its outer residue. The monomial here is (z-q)^(-d-1). -/
theorem meromorphic_residue (q : O) (hq : ‖q‖<1) (f : O⟦X⟧) (d : ℕ) :
    ((HahnSeries.ofPowerSeries ℤ K ((shift q hq f).map PadicInt.Coe.ringHom)) *
      HahnSeries.single (-((d:ℤ)+1)) (1:K)).coeff (-1)=
      outerResidue (fun n => (f.coeff n : K)) q d := by
  rw [residue_eq_centered q hq f d,HahnSeries.coeff_mul_single,mul_one,
    show (-1:ℤ)-(-((d:ℤ)+1))=(d:ℤ) by omega,HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_map]
  rfl

#print axioms meromorphic_residue
#print axioms shift_parameter
#print axioms residue_eq_centered
end
end MagicSquareCenter.MixedAbelDiskPole
