import MagicSquareResearch.MixedAbelDiskDivisorChart

/-! Local point ideals in reciprocal coordinates. -/
namespace MagicSquareCenter.MixedAbelDiskDivisor

open Polynomial MixedCantorLog MixedAbelKernel MixedChabautyDisk
open scoped PowerSeries
noncomputable section

local instance primeSevenAtDivisorReciprocal : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "T" => (PowerSeries.X : Series)

theorem norm_reciprocal_small {x : ℚ} (h : 7∣x.den) : ‖(x:K)⁻¹‖<1 := by
  have hn : ¬7∣x.num.natAbs := by
    intro hN
    have H := Nat.dvd_gcd hN h
    rw [x.reduced.gcd_eq_one] at H
    exact (by decide : ¬7∣1) H
  have N : ‖(x.num:K)‖=1 := le_antisymm (Padic.norm_int_le_one _) (le_of_not_gt
    (fun z => hn (Int.natCast_dvd.mp (Padic.norm_intCast_lt_one_iff.mp z))))
  have D : ‖(x.den:K)‖<1 := Padic.norm_natCast_lt_one_iff.mpr h
  rw [←x.num_div_den]
  push_cast
  rwa [inv_div,norm_div,N,div_one]

/-- The nonintegral point is outside every integral finite disk. -/
theorem foreign_at_infinity (S : FiniteChart) (x y : ℚ) (hx : 7∣x.den) :
    (MixedCantorGeometry.mumford (MixedAbelRelation.pointChart x y)).map (restrictFinite S)=⊤ := by
  have x0 : x≠0 := by intro H; subst x; simp at hx
  have xn : (x:K)≠0 := by exact_mod_cast x0
  have xs := norm_reciprocal_small hx
  let a : O := ⟨(x:K)⁻¹,xs.le⟩
  have az : residue7 a=0 := (residue_eq_zero_iff_small a).mpr xs
  have H : IsUnit (1-PowerSeries.C a*S.x) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply unit_of_residue
    simp only [map_sub,map_mul,map_one,PowerSeries.constantCoeff_C,az,zero_mul,sub_zero]
    exact one_ne_zero
  have E : includeSeries S.x-rationalScalar x =
      (-rationalScalar x)*includeSeries (1-PowerSeries.C a*S.x) := by
    have U : rationalScalar x*includeSeries (PowerSeries.C a)=1 := by
      rw [←scalar_integral,rationalScalar_apply,←map_mul]
      change scalar ((x:K)*(x:K)⁻¹)=1
      rw [mul_inv_cancel₀ xn,map_one]
    rw [map_sub,map_mul,map_one]
    linear_combination -(includeSeries S.x)*U
  have U : IsUnit (includeSeries S.x-rationalScalar x) := by
    rw [E]
    exact (((isUnit_iff_ne_zero.mpr x0).map rationalScalar).neg).mul (H.map includeSeries)
  rw [map_rational_point]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) U

private theorem reciprocal_derivative_unit (a : O) (az : residue7 a=0) :
    IsUnit ((infinityPolynomial O).derivative.eval a) := by
  apply unit_of_residue
  rw [←eval_map_apply residue7,az,←derivative_map]
  simp [infinityPolynomial,derivative_mul]

theorem reciprocal_center_ideal (t : Series) (t0 : t.constantCoeff=0)
    (eq : aeval t (infinityPolynomial O)=T^2) :
    localPointIdeal t T 0 0=scalarIdeal (factor 0) := by
  apply branch_point_ideal eq.symm
  · simp [infinityPolynomial]
  · rw [t0]
  · exact reciprocal_derivative_unit 0 (map_zero _)
  · rfl

/-- At the nonintegral rational point the reciprocal ordinate is the
actual parameter of the simple pole factor. -/
theorem reciprocal_point_factor {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (hx : 7∣x.den)
    (t : Series) (t0 : t.constantCoeff=0) (eq : aeval t (infinityPolynomial O)=T^2) :
    ∃ (a q : O), (a:K)=(x:K)⁻¹ ∧ (q:K)=(y:K)/(x:K)^3 ∧ ‖q‖<1 ∧ q≠0 ∧
      localPointIdeal t T a q=scalarIdeal (factor q) := by
  have x0 : x≠0 := by intro H; subst x; simp at hx
  have xn : (x:K)≠0 := by exact_mod_cast x0
  have xs := norm_reciprocal_small hx
  obtain ⟨qn,q0⟩ := infinity_parameter h hx
  have qs : ‖(y:K)/(x:K)^3‖<1 := qn.trans_lt (by norm_num)
  let a : O := ⟨(x:K)⁻¹,xs.le⟩
  let q : O := ⟨(y:K)/(x:K)^3,qs.le⟩
  have az : residue7 a=0 := (residue_eq_zero_iff_small a).mpr xs
  have yc : (y:K)^2=(x:K)*((x:K)^4-16*(x:K)^3+126*(x:K)^2+80*(x:K)+1) := by
    unfold MixedPairHalf.D at h
    exact_mod_cast h
  have curve : q^2=(infinityPolynomial O).eval a := by
    apply Subtype.ext
    have E := inverse_coordinate_equation xn yc
    change ((y:K)/(x:K)^3)^2 = PadicInt.Coe.ringHom ((infinityPolynomial O).eval a)
    rw [←eval_map_apply PadicInt.Coe.ringHom]
    change ((y:K)/(x:K)^3)^2 = ((infinityPolynomial O).map PadicInt.Coe.ringHom).eval (x:K)⁻¹
    simpa only [infinityPolynomial,Polynomial.map_mul,Polynomial.map_add,Polynomial.map_sub,
      Polynomial.map_pow,Polynomial.map_one,Polynomial.map_X,Polynomial.map_ofNat] using E
  have qnz : q≠0 := by
    intro E
    apply q0
    change PadicInt.Coe.ringHom q=0
    rw [E,map_zero]
  refine ⟨a,q,rfl,rfl,qs,qnz,?_⟩
  apply branch_point_ideal eq.symm curve
  · rw [t0,map_zero,az]
  · exact reciprocal_derivative_unit a az
  · rfl

#print axioms foreign_at_infinity
#print axioms reciprocal_center_ideal
#print axioms reciprocal_point_factor
end
end MagicSquareCenter.MixedAbelDiskDivisor
