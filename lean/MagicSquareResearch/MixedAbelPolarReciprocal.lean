import MagicSquareResearch.MixedAbelDiskPole
import Mathlib.Algebra.Polynomial.Reverse

/-! The inverse of a disk pole on the outer circle, over the integral ring. -/
namespace MagicSquareCenter.MixedAbelPolar
open MixedAbelDiskPole Polynomial
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]

def polePolynomial (a : O) (d : ℕ) : O[X] := (X-C a)^(d+1)

def reversedInverse (a : O) (d : ℕ) : O⟦X⟧ :=
  PowerSeries.rescale a (PowerSeries.invOneSubPow O (d+1)).val

theorem pole_degree (a : O) (d : ℕ) : (polePolynomial a d).natDegree=d+1 := by
  simp [polePolynomial,natDegree_pow]

theorem pole_reverse (a : O) (k : ℕ) : ((X-C a)^k).reverse=(1-C a*X)^k := by
  have E : (X-C a).reverse=1-C a*X := by simp [reverse]
  induction k with
  | zero => simpa only [pow_zero, map_one] using (reverse_C (1 : O))
  | succ k ih => rw [pow_succ,reverse_mul_of_domain,ih,E,pow_succ]

theorem reversed_inverse_eq (a : O) (d : ℕ) :
    ((polePolynomial a d).reverse:O⟦X⟧)*reversedInverse a d=1 := by
  have E := congrArg (PowerSeries.rescale a)
    (PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one O d)
  rw [polePolynomial,pole_reverse]
  simp only [Polynomial.coe_pow,Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_one,
    Polynomial.coe_C,Polynomial.coe_X]
  rw [mul_comm]
  simpa only [reversedInverse,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    map_mul,map_pow,map_one,map_sub,PowerSeries.rescale_X] using E

theorem reversed_coeff (a : O) (d n : ℕ) :
    (reversedInverse a d).coeff n=a^n*((d+n).choose d : O) := by
  simp [reversedInverse,PowerSeries.coeff_rescale,PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]

theorem reversed_decay (a : O) (d n : ℕ) : ‖(reversedInverse a d).coeff n‖≤‖a‖^n := by
  rw [reversed_coeff,norm_mul,norm_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)

theorem reversed_cast (a : O) (d n : ℕ) :
    ((reversedInverse a d).coeff n:K)=(outerPole (a:K) d).coeff n := by
  rw [reversed_coeff,outerPole_coeff,PadicInt.coe_mul,PadicInt.coe_pow,PadicInt.coe_natCast]

#print axioms reversed_inverse_eq
#print axioms reversed_decay
end
end MagicSquareCenter.MixedAbelPolar
