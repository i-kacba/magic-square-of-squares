import MagicSquareResearch.MixedAbelDiskDivisorOrder

/-! The exact principal factorization at infinity, including its center. -/
namespace MagicSquareCenter.MixedAbelDiskDivisor

open MixedCantorLog MixedAbelRelation
open MixedCantorGeometry (Affine)
open scoped PowerSeries
noncomputable section

local instance primeSevenAtDivisorComplete : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]

private theorem frac_ne_zero' {a : Disk} (an : a≠0) : frac a≠0 := by
  simpa only [map_zero] using (IsFractionRing.injective Disk FunctionField).ne an

private theorem frac_center_nonzero {a : Disk} (an : atCenter a≠0) : frac a≠0 :=
  frac_ne_zero' (fun h => an (by rw [h,map_zero]))

private theorem center_parameter : atCenter (factor 0)=0 := by simp [factor]

private theorem no_smaller_order {a b c d : Disk}
    (az : atCenter a≠0) (bz : atCenter b≠0) (dz : atCenter d≠0)
    {i j : ℤ} (h : frac a/frac b*poleParameter^i=frac c/frac d*poleParameter^j) :
    ¬i<j := by
  intro lt
  let k := (j-i).toNat
  have cast_k : (k:ℤ)=j-i := Int.toNat_of_nonneg (by omega)
  have E := congrArg (fun w : FunctionField => w*poleParameter^(-i)) h
  change frac a/frac b*poleParameter^i*poleParameter^(-i) =
    frac c/frac d*poleParameter^j*poleParameter^(-i) at E
  simp only [mul_assoc,←zpow_add₀ poleParameter_ne_zero,add_neg_cancel,zpow_zero,mul_one] at E
  rw [←sub_eq_add_neg,←cast_k,zpow_natCast] at E
  have A : frac (a*d)=frac (c*b*(factor 0)^k) := by
    simp only [map_mul,map_pow]
    calc
      _ = (frac a/frac b)*(frac b*frac d) := by field_simp [frac_center_nonzero bz]
      _ = (frac c/frac d*poleParameter^k)*(frac b*frac d) := by rw [E]
      _ = _ := by field_simp [frac_center_nonzero dz]
  have B := congrArg atCenter ((IsFractionRing.injective Disk FunctionField) A)
  simp only [map_mul,map_pow,center_parameter,zero_pow (by omega : k≠0),mul_zero] at B
  exact mul_ne_zero az dz B

private theorem center_orders_equal {a b c d : Disk}
    (az : atCenter a≠0) (bz : atCenter b≠0) (cz : atCenter c≠0) (dz : atCenter d≠0)
    {i j : ℤ} (h : frac a/frac b*poleParameter^i=frac c/frac d*poleParameter^j) : i=j :=
  le_antisymm (le_of_not_gt (no_smaller_order cz dz bz h.symm))
    (le_of_not_gt (no_smaller_order az bz dz h))

private theorem signed_ratio' (z : FunctionField) (zn : z≠0) (m : ℤ) :
    z^m.toNat/z^(-m).toNat=z^m := by
  rw [←zpow_natCast,←zpow_natCast,←zpow_sub₀ zn,
    show (m.toNat:ℤ)-((-m).toNat:ℤ)=m by omega]

/-- At the center of the reciprocal chart the pole exponent is exactly
the exponent supplied by the point class in the relation. -/
theorem infinity_center_order (S : InfinityChart)
    {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h false)^m) :
    ∃ a b : Disk, atCenter a≠0 ∧ atCenter b≠0 ∧
      infinityFunction S f=(frac a/frac b)*poleParameter^(-m) := by
  obtain ⟨a,b,an,bn,E,deg⟩ := norm_degree_of_infinity_relation h m n f rel
  obtain ⟨A,Az,H⟩ := affine_pole_form S a an
  obtain ⟨B,Bz,I⟩ := affine_pole_form S b bn
  refine ⟨A,B,Az,Bz,?_⟩
  rw [E,map_div₀,infinityFunction_apply,infinityFunction_apply,H,I]
  have power : -(m:ℤ)=((QuadraticAlgebra.norm b).natDegree:ℤ)-(QuadraticAlgebra.norm a).natDegree := by omega
  rw [power,zpow_sub₀ poleParameter_ne_zero,zpow_natCast,zpow_natCast]
  field_simp [poleParameter_ne_zero,frac_center_nonzero Bz]

private theorem punctured_ratio (S : InfinityChart) {x y : ℚ}
    (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    (h : y^2=x*MixedPairHalf.D x) (hx : 7∣x.den)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h false)^m) :
    ∃ (q : O) (u : Diskˣ) (k : ℤ), (q:K)=(y:K)/(x:K)^3 ∧ ‖q‖<1 ∧ q≠0 ∧
      infinityFunction S f=frac (u:Disk)*poleParameter^k*(frac (factor q))^m := by
  obtain ⟨a,b,q,bn,rq,qs,qn,E,I⟩ := punctured_infinity_relation S P Q h hx m n f rel
  simp only [Ideal.span_singleton_pow,Ideal.span_singleton_mul_span_singleton] at I
  obtain ⟨v,V⟩ := Ideal.span_singleton_eq_span_singleton.mp I.symm
  have G := congrArg puncturedFunction V
  simp only [map_mul,map_pow,punctured_function_include] at G
  have Bn : puncturedFunction (restrictInfinity S b)≠0 := by
    rw [←infinityFunction_apply]
    have T : algebraMap Affine (FractionRing Affine) b ≠0 := by
      simpa only [map_zero] using (IsFractionRing.injective Affine (FractionRing Affine)).ne bn
    simpa only [map_zero] using (infinityFunction S).injective.ne T
  have Dn : frac (factor q)≠0 := frac_ne_zero' (factor_ne_zero q)
  obtain ⟨u,k,U⟩ := punctured_unit v
  refine ⟨q,u,k,rq,qs,qn,?_⟩
  rw [E,map_div₀,infinityFunction_apply,infinityFunction_apply,←U,←signed_ratio' _ Dn m]
  field_simp [Bn,Dn]
  linear_combination -G

/-- Exact factorization on the entire infinity disk. The unit is integral
on the bounded disk after inverting seven. -/
theorem infinity_relation (S : InfinityChart)
    (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (hx : 7∣x.den)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h false)^m) :
    ∃ (q : O) (u : Diskˣ), (q:K)=(y:K)/(x:K)^3 ∧ ‖q‖<1 ∧ q≠0 ∧
      infinityFunction S f=frac (u:Disk)*((frac (factor q))^m/poleParameter^m) := by
  obtain ⟨q,u,k,rq,qs,qn,E⟩ := punctured_ratio S P Q h hx m n f rel
  obtain ⟨A,B,An,Bn,H⟩ := infinity_center_order S h m n f rel
  let C := (u:Disk)*(factor q)^m.toNat
  let D := (factor q)^(-m).toNat
  have F : atCenter (factor q)≠0 := by
    have H : atCenter (factor q)=-(q:K) := by simp [factor]
    rw [H]
    exact neg_ne_zero.mpr (PadicInt.coe_ne_zero.mpr qn)
  have Cz : atCenter C≠0 := by
    simp only [C,map_mul,map_pow]
    exact mul_ne_zero (u.isUnit.map atCenter).ne_zero (pow_ne_zero _ F)
  have Dz : atCenter D≠0 := by
    simp only [D,map_pow]
    exact pow_ne_zero _ F
  have I : infinityFunction S f=(frac C/frac D)*poleParameter^k := by
    rw [E]
    simp only [C,D,map_mul,map_pow,mul_div_assoc,
      signed_ratio' (frac (factor q)) (frac_ne_zero' (factor_ne_zero q)) m]
    ac_rfl
  have e := center_orders_equal Cz Dz An Bn (I.symm.trans H)
  refine ⟨q,u,rq,qs,qn,?_⟩
  rw [E,e,zpow_neg,div_eq_mul_inv]
  ac_rfl

#print axioms infinity_center_order
#print axioms infinity_relation
end
end MagicSquareCenter.MixedAbelDiskDivisor
