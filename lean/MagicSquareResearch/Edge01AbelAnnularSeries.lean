import MagicSquareResearch.Edge01AbelLogError
import MagicSquareResearch.MixedAbelBoundary
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! The Cauchy ring at 43 and its logarithm, following the annular construction in MixedAbel. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular

open Filter Topology Polynomial
open MagicSquareCenter.MixedAbelBoundary (logPartial derivative_logPartial)
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "K" => ℚ_[43]
local notation "O" => ℤ_[43]
abbrev LaurentCoefficients := ℤ → K

def mass (r : ℝ) (a : LaurentCoefficients) (i : ℤ) := ‖a i‖*r^i
def Good (r : ℝ) (a : LaurentCoefficients) := Summable (mass r a)

private theorem nonneg {r : ℝ} (rp : 0<r) (a : LaurentCoefficients) (i : ℤ) :
    0 ≤ mass r a i := mul_nonneg (norm_nonneg _) (zpow_nonneg rp.le _)

def shear : ℤ × ℤ ≃ ℤ × ℤ where
  toFun x := (x.2,x.1-x.2)
  invFun x := (x.1+x.2,x.1)
  left_inv := by rintro ⟨i,j⟩; dsimp; ext <;> dsimp; omega
  right_inv := by rintro ⟨i,j⟩; dsimp; ext <;> dsimp; omega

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

private theorem integral_bound (f : O⟦X⟧) :
    ∃ B : ℝ, 0≤B ∧ ∀ n, ‖(f.map PadicInt.Coe.ringHom).coeff n‖≤B :=
  ⟨1,zero_le_one,fun n => by rw [PowerSeries.coeff_map]; exact (f.coeff n).property⟩

def integral (rs : r.val<1) : O⟦X⟧ →+* Series r where
  toFun f := positive (f.map PadicInt.Coe.ringHom) rs (integral_bound f)
  map_one' := ext fun i => by
    change up (PowerSeries.map PadicInt.Coe.ringHom 1) i=_
    rw [map_one]; by_cases h : i=0 <;> by_cases s : 0 ≤ i <;>
      simp [up,h,s,PowerSeries.coeff_one,show (i.toNat=0 ↔ i≤0) by omega]; omega
  map_zero' := ext fun i => by change up (PowerSeries.map PadicInt.Coe.ringHom 0) i=_; simp [up]
  map_add' x y := ext fun i => by
    change up (PowerSeries.map PadicInt.Coe.ringHom (x+y)) i=up _ i+up _ i
    by_cases h : 0 ≤ i <;> simp [up,h]
  map_mul' x y := ext fun i => by
    change up (PowerSeries.map PadicInt.Coe.ringHom (x*y)) i=convolution _ _ i
    rw [map_mul]; exact up_mul ..

theorem integral_coeff (rs : r.val<1) (w : O⟦X⟧) (i : ℤ) :
    (integral rs w).coeff i=up (w.map PadicInt.Coe.ringHom) i := rfl

theorem integral_C (rs : r.val<1) (a : O) :
    integral rs (PowerSeries.C a)=scalar (a:K) := by
  ext i
  rw [integral_coeff,PowerSeries.map_C]
  change up (PowerSeries.C (a:K)) i=if i=0 then (a:K) else 0
  by_cases z : i=0
  · subst i; simp [up]
  · by_cases s : 0 ≤ i
    · simp [up,s,PowerSeries.coeff_C,show i.toNat≠0 by omega,z]
    · simp [up,s,z]

def disk (rs : r.val<1) : BoundedDisk43 →+* Series r :=
  IsLocalization.Away.lift uniformizer43 (g:=integral rs) (by
    rw [uniformizer43,integral_C]
    exact ((isUnit_iff_ne_zero.mpr (by norm_num : ((43:O):K)≠0)).map scalar))

theorem disk_series (rs : r.val<1) (w : O⟦X⟧) :
    disk rs (includeSeries43 w)=integral rs w :=
  IsLocalization.Away.lift_eq _ _ _


end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre.Annular

