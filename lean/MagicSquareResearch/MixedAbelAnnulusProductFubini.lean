import MagicSquareResearch.MixedAbelPreparedBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Absolute coefficient estimates on a single annular circle and Fubini for its Cauchy products. -/
namespace MagicSquareCenter.MixedAbelAnnulusProduct
open Filter Topology MixedAbelBoundary
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "K" => ℚ_[7]

def mass (r : ℝ) (a : LaurentCoefficients) (i : ℤ) := ‖a i‖*r^i
def Good (r : ℝ) (a : LaurentCoefficients) := Summable (mass r a)

private theorem nonneg {r : ℝ} (rp : 0<r) (a : LaurentCoefficients) (i : ℤ) :
    0≤mass r a i := mul_nonneg (norm_nonneg _) (zpow_nonneg rp.le _)

def shear : ℤ × ℤ ≃ ℤ × ℤ where
  toFun x := (x.2,x.1-x.2)
  invFun x := (x.1+x.2,x.1)
  left_inv := by rintro ⟨i,j⟩; dsimp; ext <;> dsimp <;> omega
  right_inv := by rintro ⟨i,j⟩; dsimp; ext <;> dsimp <;> omega

variable {r : ℝ} {a b c : LaurentCoefficients}

theorem weighted_product (rp : 0<r) (A : Good r a) (B : Good r b) :
    Summable fun x : ℤ × ℤ => ‖a x.2*b (x.1-x.2)‖*r^x.1 := by
  have H := (A.mul_of_nonneg B (nonneg rp a) (nonneg rp b)).comp_injective shear.injective
  apply H.congr; rintro ⟨k,i⟩
  change (‖a i‖*r^i)*(‖b (k-i)‖*r^(k-i))=_
  rw [norm_mul,show r^k=r^i*r^(k-i) by rw [←zpow_add₀ rp.ne',show i+(k-i)=k by omega]]; ring

theorem pair_summable (rp : 0<r) (A : Good r a) (B : Good r b) (k : ℤ) :
    Summable (fun i => ‖a i*b (k-i)‖) := by
  have H := ((weighted_product rp A B).prod_factor k).mul_right (r^k)⁻¹
  simpa only [mul_assoc,mul_inv_cancel₀ (zpow_ne_zero _ rp.ne'),mul_one] using H

theorem good_mul (rp : 0<r) (A : Good r a) (B : Good r b) : Good r (convolution a b) := by
  apply Summable.of_nonneg_of_le (nonneg rp _) _ (weighted_product rp A B).prod
  intro k
  change ‖∑' i, a i*b (k-i)‖*r^k≤∑' i, ‖a i*b (k-i)‖*r^k
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (pair_summable rp A B k))
    (zpow_nonneg rp.le k)

private theorem triple (rp : 0<r) (A : Good r a) (B : Good r b) (C : Good r c) (k : ℤ) :
    Summable fun x : ℤ × ℤ => a x.1*b x.2*c (k-(x.1+x.2)) := by
  have AB := A.mul_of_nonneg B (nonneg rp a) (nonneg rp b)
  have ABC := AB.mul_of_nonneg C (fun x => mul_nonneg (nonneg rp _ _) (nonneg rp _ _)) (nonneg rp c)
  let f (x : ℤ × ℤ) : (ℤ × ℤ) × ℤ := (x,k-(x.1+x.2))
  have J := (ABC.comp_injective (show Function.Injective f from fun _ _ e => congrArg Prod.fst e)).mul_right (r^k)⁻¹
  apply Summable.of_norm
  apply J.congr; rintro ⟨i,j⟩
  change (‖a i‖*r^i*(‖b j‖*r^j)*(‖c (k-(i+j))‖*r^(k-(i+j))))*(r^k)⁻¹=_
  have W : r^i*r^j*r^(k-(i+j))=r^k := by
    rw [←zpow_add₀ rp.ne',←zpow_add₀ rp.ne',show i+j+(k-(i+j))=k by omega]
  rw [norm_mul,norm_mul]
  calc
    _ = (‖a i‖*‖b j‖*‖c (k-(i+j))‖)*(r^i*r^j*r^(k-(i+j)))*(r^k)⁻¹ := by ring
    _ = _ := by rw [W,mul_inv_cancel_right₀ (zpow_ne_zero _ rp.ne')]

theorem conv_assoc (rp : 0<r) (A : Good r a) (B : Good r b) (C : Good r c) :
    convolution (convolution a b) c=convolution a (convolution b c) := by
  funext k
  let f (x : ℤ × ℤ) := a x.1*b x.2*c (k-(x.1+x.2))
  have S : Summable f := triple rp A B C k
  calc
    _ = ∑' u, ∑' i, f (shear (u,i)) := by
      unfold convolution
      apply tsum_congr; intro u
      rw [←tsum_mul_right]
      apply tsum_congr; intro i
      simp [f,shear]
    _ = ∑' x, f (shear x) := (S.comp_injective shear.injective).tsum_prod.symm
    _ = ∑' x, f x := shear.tsum_eq f
    _ = _ := by
      rw [S.tsum_prod]
      unfold convolution
      apply tsum_congr; intro i
      rw [←tsum_mul_left]
      apply tsum_congr; intro j
      simp only [f,mul_assoc,sub_add_eq_sub_sub]

theorem conv_comm (a b : LaurentCoefficients) : convolution a b=convolution b a := by
  funext k
  let e : ℤ ≃ ℤ := ⟨fun i => k-i,fun i => k-i,by intro i; change k-(k-i)=i; omega,by intro i; change k-(k-i)=i; omega⟩
  calc
    _ = ∑' i, b (k-i)*a (k-(k-i)) := by simp [convolution,mul_comm]
    _ = _ := e.tsum_eq (fun j => b j*a (k-j))

#print axioms conv_assoc
end
end MagicSquareCenter.MixedAbelAnnulusProduct
