import MagicSquareResearch.MixedAbelAnnulusProductPrepared
import MagicSquareResearch.MixedAbelPolarReciprocal
import MagicSquareResearch.MixedAbelPolarResidue

/-! Agreement of the annular and centered residues for a cleared pole.
The numerator is allowed to be any element of the bounded disk ring. -/
namespace MagicSquareCenter.MixedAbelPolar
open MixedAbelDiskDivisor (Disk factor includeSeries frac FunctionField)
open MixedAbelAnnulusProduct MixedAbelDiskPole
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
variable {r : Radius}

theorem up_eq_positive (g : K⟦X⟧) : up g=positiveCoefficients (fun n => g.coeff n) := by
  funext i
  by_cases h : 0 ≤ i <;> simp [up,positiveCoefficients,h]

def annularPole (a : O) (d : ℕ) (small : ‖a‖<r.val) : Series r :=
  inverseSeries (d+1) (reversedInverse a d) (norm_nonneg _) small (reversed_decay a d)

theorem annularPole_coeff (a : O) (d : ℕ) (small : ‖a‖<r.val) (i : ℤ) :
    (annularPole a d small).coeff i=poleCoefficients a d i := by
  rw [annularPole,inverseSeries,mono_mul,one_mul]
  change down (reversedInverse a d) (i-(-((d+1:ℕ):ℤ)))=_
  unfold down up poleCoefficients
  by_cases h : i ≤ -((d:ℤ)+1)
  · rw [if_pos h,if_pos (by omega),PowerSeries.coeff_map]
    rw [show (-(i-(-((d+1:ℕ):ℤ)))).toNat=(-i-(d:ℤ)-1).toNat by omega]
    exact reversed_cast a d _
  · rw [if_neg h,if_neg (by omega)]

theorem annularPole_inverse (rs : r.val<1) (a : O) (d : ℕ) (small : ‖a‖<r.val) :
    (disk rs (factor a))^(d+1)*annularPole a d small=1 := by
  have E := prepared_inverse_mul rs (polePolynomial a d) (reversedInverse a d)
    (reversed_inverse_eq a d) (norm_nonneg _) small (reversed_decay a d)
  rw [pole_degree] at E
  simpa only [annularPole,polePolynomial,Polynomial.coe_pow,Polynomial.coe_sub,Polynomial.coe_X,
    Polynomial.coe_C,map_pow,factor] using E

theorem annular_residue_of_clear (rs : r.val<1) (a : O) (d : ℕ) (small : ‖a‖<r.val)
    (L : Series r) (f : FunctionField) (b : Disk)
    (fieldEq : f=frac b/(frac (factor a))^(d+1))
    (ringEq : L*(disk rs (factor a))^(d+1)=disk rs b) :
    L.coeff (-1)=(localExpansion a (small.trans rs) f).coeff (-1) := by
  have E : L=disk rs b*annularPole a d small := by
    rw [←ringEq,mul_assoc,annularPole_inverse rs a d small,mul_one]
  rw [E,mul_coeff,localExpansion_residue a (small.trans rs) f b d fieldEq]
  change MixedAbelBoundary.convolution (up (regularSeries b)) (annularPole a d small).coeff (-1)=_
  rw [show (annularPole a d small).coeff=poleCoefficients a d from funext (annularPole_coeff a d small)]
  rw [up_eq_positive]
  exact convolution_residue _ _ _

#print axioms annular_residue_of_clear
end
end MagicSquareCenter.MixedAbelPolar
