import MagicSquareResearch.MixedAbelAnnulusProductFubini
import Mathlib.Algebra.Ring.MinimalAxioms

/-! The Cauchy ring at a fixed positive radius. -/
namespace MagicSquareCenter.MixedAbelAnnulusProduct
open Filter Topology MixedAbelBoundary
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "K" => ℚ_[7]
abbrev Radius := {r : ℝ // 0<r}
structure Series (r : Radius) where
  coeff : LaurentCoefficients
  good : Good r.val coeff

variable {r : Radius}

@[ext] theorem ext {x y : Series r} (h : ∀ i, x.coeff i=y.coeff i) : x=y := by
  cases x; cases y; congr; exact funext h

def mono (j : ℤ) (c : K) : Series r where
  coeff i := if i=j then c else 0
  good := by
    apply summable_of_ne_finset_zero (s:={j})
    intro i hi; simp_all [mass]

instance : Zero (Series r) := ⟨⟨0,by unfold Good mass; simp⟩⟩
instance : One (Series r) := ⟨mono 0 1⟩
instance : Add (Series r) := ⟨fun x y => ⟨x.coeff+y.coeff,by
  apply Summable.of_nonneg_of_le (fun i => mul_nonneg (norm_nonneg _) (zpow_nonneg r.property.le i))
    _ (x.good.add y.good)
  intro i
  exact (mul_le_mul_of_nonneg_right (norm_add_le _ _) (zpow_nonneg r.property.le i)).trans_eq (add_mul ..)⟩⟩
instance : Neg (Series r) := ⟨fun x => ⟨-x.coeff,by apply x.good.congr; intro i; simp [mass]⟩⟩
instance : Mul (Series r) := ⟨fun x y => ⟨convolution x.coeff y.coeff,good_mul r.property x.good y.good⟩⟩

@[simp] theorem zero_coeff (k : ℤ) : (0:Series r).coeff k=0 := rfl
@[simp] theorem mono_coeff (j : ℤ) (c : K) (k : ℤ) : (mono j c : Series r).coeff k=(if k=j then c else 0) := rfl
@[simp] theorem one_coeff (k : ℤ) : (1:Series r).coeff k=(if k=0 then 1 else 0) := rfl
@[simp] theorem add_coeff (x y : Series r) (k : ℤ) : (x+y).coeff k=x.coeff k+y.coeff k := rfl
@[simp] theorem neg_coeff (x : Series r) (k : ℤ) : (-x).coeff k= -x.coeff k := rfl
theorem mul_coeff (x y : Series r) (k : ℤ) : (x*y).coeff k=convolution x.coeff y.coeff k := rfl

@[simp] theorem mono_mul (j : ℤ) (c : K) (x : Series r) (k : ℤ) :
    (mono j c*x).coeff k=c*x.coeff (k-j) := by
  rw [mul_coeff]; simp [convolution,ite_mul]

instance : CommRing (Series r) := CommRing.ofMinimalAxioms
  (fun _ _ _ => ext fun k => by simp [add_assoc])
  (fun _ => ext fun k => by simp)
  (fun _ => ext fun k => by simp)
  (fun x y z => ext (congrFun (conv_assoc r.property x.good y.good z.good)))
  (fun x y => ext (congrFun (conv_comm x.coeff y.coeff)))
  (fun x => ext fun k => by change (mono 0 1*x).coeff k=_; simp)
  (fun x y z => ext fun k => by
    simp only [add_coeff,mul_coeff,convolution,mul_add]
    exact ((pair_summable r.property x.good y.good k).of_norm.tsum_add
      (pair_summable r.property x.good z.good k).of_norm))

@[simp] theorem sub_coeff (x y : Series r) (k : ℤ) : (x-y).coeff k=x.coeff k-y.coeff k := by
  rw [sub_eq_add_neg,add_coeff,neg_coeff,sub_eq_add_neg]

def scalar : K →+* Series r where
  toFun := mono 0
  map_zero' := ext fun i => by simp
  map_one' := rfl
  map_add' x y := ext fun i => by by_cases h : i=0 <;> simp [h]
  map_mul' x y := ext fun i => by by_cases h : i=0 <;> simp [h]

instance : Algebra ℚ (Series r) := ((scalar (r:=r)).comp (algebraMap ℚ K)).toAlgebra
theorem rat_smul (q : ℚ) (x : Series r) (i : ℤ) : (q • x).coeff i=(q:K)*x.coeff i := by
  change (mono 0 (q:K)*x).coeff i=_
  simp

end
end MagicSquareCenter.MixedAbelAnnulusProduct
