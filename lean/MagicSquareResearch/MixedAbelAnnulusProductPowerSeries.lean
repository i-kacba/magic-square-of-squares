import MagicSquareResearch.MixedAbelAnnulusProductRing
import MagicSquareResearch.MixedAbelPolarCoefficients
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Ordinary power series inside the circle and reversed power series outside the pole disk. -/
namespace MagicSquareCenter.MixedAbelAnnulusProduct
open MixedAbelBoundary
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "K" => ℚ_[7]
local notation "O" => ℤ_[7]
variable {r : Radius}

def up (g : K⟦X⟧) (i : ℤ) : K := if 0 ≤ i then g.coeff i.toNat else 0
@[simp] theorem up_nat (g : K⟦X⟧) (n : ℕ) : up g n=g.coeff n := by simp [up]
theorem up_neg (g : K⟦X⟧) {i : ℤ} (h : i<0) : up g i=0 := if_neg (by omega)

theorem up_mul (f g : K⟦X⟧) (k : ℤ) : up (f*g) k=convolution (up f) (up g) k := by
  let t (i : ℤ) := up f i*up g (k-i)
  have sup : Function.support t ⊆ Set.range (fun n : ℕ => (n:ℤ)) := by
    intro i hi
    by_cases h : 0 ≤ i
    · exact ⟨i.toNat,Int.toNat_of_nonneg h⟩
    · exact False.elim (hi (by simp [t,up_neg f (by omega : i<0)]))
  change up (f*g) k=∑' i,t i
  rw [← (show Function.Injective (fun n : ℕ => (n:ℤ)) from Nat.cast_injective).tsum_eq sup]
  cases k with
  | negSucc n =>
    rw [up_neg _ (by omega)]
    have Z (j : ℕ) : t (j:ℤ)=0 := by simp [t,up_neg g (show Int.negSucc n-(j:ℤ)<0 by omega)]
    simp [Z]
  | ofNat n =>
    change up (f*g) (n:ℤ)=_
    rw [up_nat,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [tsum_eq_sum (s:=Finset.range (n+1)) (by
      intro j hj; have h : n<j := by simpa using hj
      simp [t,up_neg g (by omega : (n:ℤ)-(j:ℤ)<0)])]
    apply Finset.sum_congr rfl
    intro j hj
    have H : j≤n := by simpa using hj
    change _=up f (j:ℤ)*up g ((n:ℤ)-j)
    rw [←Nat.cast_sub H,up_nat,up_nat]

theorem reflect_mul (a b : LaurentCoefficients) (k : ℤ) :
    convolution (fun i => a (-i)) (fun i => b (-i)) k=convolution a b (-k) := by
  let e : ℤ ≃ ℤ := Equiv.neg ℤ
  calc
    _ = ∑' i, a (e i)*b ((-k)-(e i)) := by
      unfold convolution; apply tsum_congr; intro i
      change a (-i)*b (-(k-i))=a (-i)*b (-k- -i)
      rw [show -(k-i)= -k- -i by omega]
    _ = _ := e.tsum_eq (fun j => a j*b (-k-j))

def positive (g : K⟦X⟧) (rs : r.val<1) (bound : ∃ B : ℝ, 0≤B ∧ ∀ n, ‖g.coeff n‖≤B) : Series r where
  coeff := up g
  good := by
    obtain ⟨B,hB,H⟩ := bound
    let j (n : ℕ) : ℤ := n
    apply (show Function.Injective j from Nat.cast_injective).summable_iff _ |>.mp
    · apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (zpow_nonneg r.property.le _)) _
        ((summable_geometric_of_lt_one r.property.le rs).mul_left B)
      intro n; change ‖up g (n:ℤ)‖*r.val^(n:ℤ)≤_
      rw [up_nat,zpow_natCast]; exact mul_le_mul_of_nonneg_right (H _) (pow_nonneg r.property.le _)
    · intro i hi
      have h : i<0 := by by_contra! h; exact hi ⟨i.toNat,by dsimp [j]; omega⟩
      simp [mass,up_neg g h]

def down (g : O⟦X⟧) (k : ℤ) := up (g.map PadicInt.Coe.ringHom) (-k)

def negative (g : O⟦X⟧) {ρ : ℝ} (rp : 0≤ρ) (hr : ρ<r.val)
    (decay : ∀ n, ‖g.coeff n‖≤ρ^n) : Series r where
  coeff := down g
  good := by
    let j (n : ℕ) : ℤ := -(n:ℤ)
    have J : Function.Injective j := by intro n m h; dsimp [j] at h; omega
    apply (J.summable_iff _).mp
    · apply Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (zpow_nonneg r.property.le _)) _
        (summable_geometric_of_lt_one (div_nonneg rp r.property.le) ((div_lt_one r.property).mpr hr))
      intro n
      change ‖up (g.map _) (- -(n:ℤ))‖*r.val^(-(n:ℤ))≤_
      rw [neg_neg,up_nat,PowerSeries.coeff_map,zpow_neg,zpow_natCast,div_pow,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (decay n) (inv_nonneg.mpr (pow_nonneg r.property.le _))
    · intro i hi
      have h : 0 < i := by by_contra! h; exact hi ⟨(-i).toNat,by dsimp [j]; omega⟩
      simp [mass,down,up_neg _ (by omega : -i<0)]

def disk (rs : r.val<1) : MixedAbelDiskDivisor.Disk →+* Series r where
  toFun w := positive (MixedAbelPolar.regularSeries w) rs (MixedAbelPolar.regular_bounded w)
  map_one' := ext fun i => by
    change up (MixedAbelPolar.regularSeries 1) i=_
    rw [map_one]; by_cases h : i=0 <;> by_cases s : 0 ≤ i <;> simp [up,h,s,PowerSeries.coeff_one,show (i.toNat=0 ↔ i≤0) by omega] <;> omega
  map_zero' := ext fun i => by change up (MixedAbelPolar.regularSeries 0) i=_; simp [up]
  map_add' x y := ext fun i => by change up (MixedAbelPolar.regularSeries (x+y)) i=up _ i+up _ i; by_cases h : 0 ≤ i <;> simp [up,h]
  map_mul' x y := ext fun i => by change up (MixedAbelPolar.regularSeries (x*y)) i=convolution _ _ i; rw [map_mul]; exact up_mul .. 

theorem disk_coeff (rs : r.val<1) (w : MixedAbelDiskDivisor.Disk) (i : ℤ) :
    (disk rs w).coeff i=up (MixedAbelPolar.regularSeries w) i := rfl

#print axioms disk
end
end MagicSquareCenter.MixedAbelAnnulusProduct
