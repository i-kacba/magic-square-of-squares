import MagicSquareResearch.MixedAbelAnnularResidue
import MagicSquareResearch.MixedAbelAnnulusProductRepresentation
import MagicSquareResearch.MixedAbelCenteredRegular

/-! On a disk the annular residue of the actual finite logarithm equals the
sum of the centered residues at the two divisor parameters. The finset also
covers a displacement of zero. -/
namespace MagicSquareCenter.MixedAbelPolar
open MixedAbelAnnulusProduct
open MixedAbelDiskDivisor (Disk FunctionField frac factor includeSeries)
open MixedAbelBoundary
open Polynomial hiding factor
open scoped PowerSeries LaurentSeries Classical
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FunctionField
local instance : Algebra ℚ F := ((algebraMap Disk F).comp MixedAbelDiskDivisor.rationalScalar).toAlgebra
variable {r : Radius} {rs : r.val<1}

theorem finite_log_residue_on_disk (u : Diskˣ) (q : O) (small : ‖q‖<r.val)
    (m : ℤ) (f : F) (h : Series r) (rh : Rep rs (f-1) h)
    (fac : f=frac (u:Disk)*((frac (factor q))^m/(frac (factor 0))^m))
    (W : O⟦X⟧) (N : ℕ) :
    let v := aeval (f-1) (logPartial N)*frac (includeSeries W)
    let points : Finset O := {0,q}
    (∑' n : ℕ, MixedChabautyDisk.coefficients W n * (finiteLog h N).coeff (-((n:ℤ)+1))) =
      ∑ p ∈ points, if hp : ‖p‖<1 then (localExpansion p hp v).coeff (-1) else 0 := by
  classical
  intro v points
  obtain ⟨a,where_,poles⟩ := finite_log_one_pole u q m f fac
  have sm : ‖a‖<r.val := by rcases where_ with rfl|rfl; simpa using r.property; exact small
  have ha := sm.trans rs
  obtain ⟨b,hb⟩ := poles N (includeSeries W)
  let d := m.natAbs*N
  let L := disk rs (includeSeries W)*finiteLog h N
  have represented : Rep rs v L := by
    simpa only [v,L,mul_comm] using ((rh.finiteLog N).mul (Rep.regular (rs:=rs) (includeSeries W)))
  have fieldEq : v*(frac (factor a))^(d+1)=frac b := by
    have nz : frac (factor a)≠0 := by
      simpa only [frac,map_zero] using (IsFractionRing.injective Disk F).ne (MixedAbelDiskDivisor.factor_ne_zero a)
    exact (eq_div_iff (pow_ne_zero _ nz)).mp hb
  have ringEq : L*(disk rs (factor a))^(d+1)=disk rs b := by
    have w := represented.mul ((Rep.regular (rs:=rs) (factor a)).pow (d+1))
    rw [fieldEq] at w
    exact w.unique (Rep.regular b)
  have res := annular_residue_of_clear rs a d sm L v b hb ringEq
  have pairing : L.coeff (-1)=∑' n : ℕ, MixedChabautyDisk.coefficients W n *
      (finiteLog h N).coeff (-((n:ℤ)+1)) := by
    rw [show L=disk rs (includeSeries W)*finiteLog h N from rfl,mul_coeff]
    rw [show (disk rs (includeSeries W)).coeff=up (W.map PadicInt.Coe.ringHom) from funext (disk_integral rs W), up_eq_positive]
    have E : (fun n => (W.map PadicInt.Coe.ringHom).coeff n)=MixedChabautyDisk.coefficients W := by
      funext n
      rw [PowerSeries.coeff_map]
      rfl
    rw [E]
    exact residue_pairing _ _
  rw [←pairing,res]
  have mem : a∈points := by rcases where_ with rfl|rfl <;> simp [points]
  symm
  rw [Finset.sum_eq_single_of_mem a mem]
  · simp [ha]
  · intro p _ diff
    split_ifs with hp
    · rw [show v=frac b/(frac (factor a))^(d+1) from hb]
      exact localExpansion_regular_away p hp a diff b _
    · rfl

#print axioms finite_log_residue_on_disk
end
end MagicSquareCenter.MixedAbelPolar
