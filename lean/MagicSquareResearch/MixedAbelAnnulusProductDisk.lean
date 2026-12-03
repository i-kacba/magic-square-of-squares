import MagicSquareResearch.MixedAbelAnnulusProductPowerSeries
import MagicSquareResearch.MixedAbelAnnulusProductDerivative

/-! Compatibility of the disk homomorphism with scalars and differentiation. -/
namespace MagicSquareCenter.MixedAbelAnnulusProduct
open MixedAbelDiskDivisor (Disk includeSeries uniformizer)
open scoped PowerSeries nonZeroDivisors
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "K" => ℚ_[7]
local notation "O" => ℤ_[7]
variable {r : Radius} (rs : r.val<1)

theorem disk_C (a : O) : disk rs (includeSeries (PowerSeries.C a))=scalar (a:K) := by
  ext i
  rw [disk_coeff,MixedAbelPolar.regularSeries_apply,PowerSeries.map_C]
  change up (PowerSeries.C (a:K)) i=if i=0 then (a:K) else 0
  by_cases z : i=0
  · subst i; simp [up]
  · by_cases s : 0 ≤ i
    · simp [up,s,PowerSeries.coeff_C,show i.toNat≠0 by omega,z]
    · simp [up,s,z]

theorem disk_X : disk rs (includeSeries (PowerSeries.X:O⟦X⟧))=mono 1 1 := by
  ext i
  rw [disk_coeff,MixedAbelPolar.regularSeries_apply,PowerSeries.map_X]
  by_cases s : 0 ≤ i
  · simp [up,s,PowerSeries.coeff_X,show (i.toNat=1 ↔ i=1) by omega]
  · simp [up,s,show i≠1 by omega]

theorem disk_scalar (a : K) : disk rs (MixedAbelDiskDivisor.scalar a)=scalar a := by
  obtain ⟨⟨b,c⟩,E⟩ := IsLocalization.surj (nonZeroDivisors O) a
  change a*(c.val:K)=(b:K) at E
  have H := congrArg ((disk rs).comp MixedAbelDiskDivisor.scalar) E
  simp only [map_mul,RingHom.comp_apply,MixedAbelDiskDivisor.scalar_integral,disk_C] at H
  have nz : (c.val:K)≠0 := by simpa only [ne_eq,PadicInt.coe_eq_zero] using mem_nonZeroDivisors_iff_ne_zero.mp c.property
  apply ((isUnit_iff_ne_zero.mpr nz).map (scalar (r:=r))).mul_left_inj.mp
  rw [H,←map_mul,E]

theorem D_disk_integral (g : O⟦X⟧) :
    D (disk rs (includeSeries g))=disk rs (includeSeries (PowerSeries.derivative O g)) := by
  ext i
  simp only [D_coeff,disk_coeff,MixedAbelPolar.regularSeries_apply]
  by_cases s : 0 ≤ i
  · lift i to ℕ using s
    simp [up,show 0 ≤ (i:ℤ)+1 by omega,PowerSeries.coeff_map,PowerSeries.coeff_derivative,mul_comm]
  · by_cases e : i+1=0
    · simp [e,up_neg _ (show i<0 by omega)]
    · simp [up_neg _ (show i+1<0 by omega),up_neg _ (show i<0 by omega)]

theorem D_disk (w : Disk) : D (disk rs w)=disk rs (MixedAbelPolar.diskDerivative w) := by
  obtain ⟨e,g,hg⟩ := IsLocalization.Away.surj uniformizer w
  let c := includeSeries uniformizer
  change w*c^e=includeSeries g at hg
  have dc : MixedAbelPolar.diskDerivative c=0 := by
    simp [c,uniformizer,MixedAbelPolar.diskDerivative_series]
  have C : D (disk rs c)=0 := by
    rw [D_disk_integral]; simp [uniformizer]
  have J := congrArg D (congrArg (disk rs) hg)
  have H := congrArg (disk rs) (congrArg MixedAbelPolar.diskDerivative hg)
  simp only [map_mul,map_pow,D.leibniz,D.leibniz_pow,C,smul_zero,mul_zero,nsmul_zero,zero_add,
    D_disk_integral,smul_eq_mul] at J
  simp only [MixedAbelPolar.diskDerivative.leibniz,MixedAbelPolar.diskDerivative.leibniz_pow,dc,
    smul_zero,mul_zero,nsmul_zero,zero_add,MixedAbelPolar.diskDerivative_series,smul_eq_mul,map_mul,map_pow] at H
  have U : IsUnit (disk rs c ^ e) :=
    ((IsLocalization.Away.algebraMap_isUnit (S:=Disk) uniformizer).map (disk rs)).pow e
  exact U.mul_right_inj.mp (J.trans H.symm)

#print axioms D_disk
end
end MagicSquareCenter.MixedAbelAnnulusProduct
