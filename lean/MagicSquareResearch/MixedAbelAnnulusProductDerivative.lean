import MagicSquareResearch.MixedAbelAnnulusProductRing
import Mathlib.RingTheory.Derivation.Basic

/-! Termwise differentiation and the exact error in each finite logarithm. -/
namespace MagicSquareCenter.MixedAbelAnnulusProduct
open MixedAbelBoundary Polynomial
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "K" => ℚ_[7]
variable {r : Radius}

def derivative (x : Series r) : Series r where
  coeff i := ((i+1:ℤ):K)*x.coeff (i+1)
  good := by
    have J : Function.Injective (fun i : ℤ => i+1) := by intro i j h; change i+1=j+1 at h; omega
    have H := (x.good.comp_injective J).mul_right r.val⁻¹
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (zpow_nonneg r.property.le i)) _ H
    intro i
    change ‖((i+1:ℤ):K)*x.coeff (i+1)‖*r.val^i≤(‖x.coeff (i+1)‖*r.val^(i+1))*r.val⁻¹
    rw [norm_mul,zpow_add_one₀ r.property.ne']
    calc
      _ ≤ ‖x.coeff (i+1)‖*r.val^i := by
        exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (Padic.norm_int_le_one _)) (zpow_nonneg r.property.le i)
      _ = _ := by field_simp [r.property.ne']

@[simp] theorem derivative_coeff (x : Series r) (k : ℤ) :
    (derivative x).coeff k=((k+1:ℤ):K)*x.coeff (k+1) := rfl

private theorem product_rule (x y : Series r) : derivative (x*y)=x*derivative y+y*derivative x := by
  ext k
  let f (i : ℤ) := x.coeff i*((((k-i)+1:ℤ):K)*y.coeff ((k-i)+1))
  let g (i : ℤ) := ((i:K)*x.coeff i)*y.coeff ((k+1)-i)
  have Sf : Summable f := (pair_summable r.property x.good (derivative y).good k).of_norm
  let e : ℤ ≃ ℤ := ⟨fun i => i-1,fun i => i+1,by intro i; change i-1+1=i; omega,by intro i; change i+1-1=i; omega⟩
  let t (j : ℤ) := (derivative x).coeff j * y.coeff (k-j)
  have gt (i : ℤ) : t (e i)=g i := by
    simp only [t,e,Equiv.coe_fn_mk,derivative_coeff,g,sub_add_cancel]
    rw [show k-(i-1)=k+1-i by omega]
  have Sg : Summable g := ((pair_summable r.property (derivative x).good y.good k).of_norm.comp_injective e.injective).congr gt
  rw [mul_comm y (derivative x)]
  change ((k+1:ℤ):K)*(∑' i, x.coeff i*y.coeff (k+1-i))=(∑' i,f i)+(∑' i,t i)
  rw [← e.tsum_eq t,show (fun i => t (e i))=g from funext gt,←Sf.tsum_add Sg,←tsum_mul_left]
  apply tsum_congr; intro i
  simp only [f,g,show k-i+1=k+1-i by omega,Int.cast_sub,Int.cast_add,Int.cast_one]
  ring

def D : Derivation ℚ (Series r) (Series r) := Derivation.mk'
  { toFun := derivative
    map_add' := fun x y => ext fun k => by simp [mul_add]
    map_smul' := fun q x => ext fun k => by simp [rat_smul,mul_left_comm] }
  product_rule

theorem D_coeff (x : Series r) (k : ℤ) : (D x).coeff k=((k+1:ℤ):K)*x.coeff (k+1) := rfl

def finiteLog (h : Series r) (j : ℕ) := aeval h (logPartial j)

theorem finiteLog_derivative (h b : Series r) (rel : D h=(1+h)*b) (j : ℕ) :
    D (finiteLog h j)=b-(-h)^j*b := by
  have E := congrArg (aeval h) (derivative_logPartial j)
  simp only [map_mul,map_add,map_one,aeval_X,map_sub,map_pow,map_neg] at E
  rw [finiteLog,D.map_aeval,smul_eq_mul,rel]
  linear_combination b * E

theorem powers_coeff (a b : Series r) (j : ℕ) : (a^j*b).coeff=iterated a.coeff b.coeff j := by
  induction j with
  | zero => simp [iterated]
  | succ j ih =>
    rw [pow_succ',mul_assoc]
    exact congrArg (convolution a.coeff) ih

theorem finiteLog_negative (h b : Series r) (rel : D h=(1+h)*b) (j n : ℕ) :
    -((n+1:ℕ):K)*(finiteLog h j).coeff (-((n:ℤ)+1)) =
    b.coeff (-((n:ℤ)+2))-iterated (-h).coeff b.coeff j (-((n:ℤ)+2)) := by
  have E := congrArg (fun z : Series r => z.coeff (-((n:ℤ)+2))) (finiteLog_derivative h b rel j)
  simp only [D_coeff,sub_coeff,powers_coeff,show -((n:ℤ)+2)+1= -((n:ℤ)+1) by omega] at E
  simpa only [Int.cast_neg,Int.cast_add,Int.cast_natCast,Int.cast_one,Nat.cast_add_one] using E

#print axioms D
#print axioms finiteLog_negative
end
end MagicSquareCenter.MixedAbelAnnulusProduct
