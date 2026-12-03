import MagicSquareResearch.MixedAbelKernel
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-! Generators of extended point ideals on bounded integral disk charts. -/
namespace MagicSquareCenter.MixedAbelDiskDivisor

open Polynomial MixedCantorLog MixedAbelKernel
open scoped PowerSeries nonZeroDivisors
noncomputable section

local instance primeSevenAtDivisor : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
abbrev Series := PowerSeries O
local notation "T" => (PowerSeries.X : Series)

def uniformizer : Series := PowerSeries.C (7:O)
abbrev Disk := Localization.Away uniformizer

private theorem uniformizer_ne_zero : uniformizer≠0 :=
  fun H => (by norm_num : (7:O)≠0) (by simpa [uniformizer] using congrArg PowerSeries.constantCoeff H)

instance : IsDomain Disk := IsLocalization.Away.isDomain Disk uniformizer_ne_zero

def includeSeries : Series →+* Disk := algebraMap Series Disk

theorem includeSeries_injective : Function.Injective includeSeries :=
  IsLocalization.injective Disk (powers_le_nonZeroDivisors_of_noZeroDivisors uniformizer_ne_zero)

private theorem constant_unit (u : O⁰) : IsUnit ((includeSeries.comp PowerSeries.C) u) := by
  obtain ⟨u,hu⟩ := u
  change IsUnit (includeSeries (PowerSeries.C u))
  have un : u≠0 := mem_nonZeroDivisors_iff_ne_zero.mp hu
  have E := congrArg (includeSeries.comp PowerSeries.C) (PadicInt.unitCoeff_spec un)
  change includeSeries (PowerSeries.C u)=
    (includeSeries.comp PowerSeries.C) ((PadicInt.unitCoeff un:O)*(7:O)^u.valuation) at E
  rw [E,map_mul,map_pow]
  exact ((PadicInt.unitCoeff un).isUnit.map _).mul
    ((IsLocalization.Away.algebraMap_isUnit (S:=Disk) uniformizer).pow _)

def scalar : K →+* Disk := IsLocalization.lift (S:=K) constant_unit
def rationalScalar : ℚ →+* Disk := scalar.comp (Rat.castHom K)

@[simp] theorem scalar_integral (u : O) :
    scalar (u:K)=includeSeries (PowerSeries.C u) :=
  IsLocalization.lift_eq (S:=K) constant_unit u

def factor (q : O) : Disk := includeSeries (T-PowerSeries.C q)

theorem factor_ne_zero (q : O) : factor q≠0 := by
  intro E
  have H := includeSeries_injective (E.trans (map_zero includeSeries).symm)
  have C := congrArg (PowerSeries.coeff (R:=O) 1) H
  simp [PowerSeries.coeff_X] at C

def scalarIdeal (x : Disk) : Ideal Disk := Ideal.span {x}

private theorem span_pair_left {R : Type*} [CommRing R] {a b : R} (h : a∣b) :
    (Ideal.span {a,b}:Ideal R)=Ideal.span {a} := by
  rw [←Set.singleton_union,Ideal.span_union]
  rw [sup_eq_left]
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton.mpr h))

private theorem span_pair_right {R : Type*} [CommRing R] {a b : R} (h : b∣a) :
    (Ideal.span {a,b}:Ideal R)=Ideal.span {b} := by
  rw [Set.pair_comm]
  exact span_pair_left h

private theorem rhs_divides_of_mul_unit {R : Type*} [CommRing R] {a b t : R}
    (unit : IsUnit b) (h : t∣a*b) : t∣a := by
  obtain ⟨u,hu⟩ := unit
  obtain ⟨s,hs⟩ := h
  refine ⟨s*↑u⁻¹,?_⟩
  calc
    a = (a*b)*↑u⁻¹ := by rw [←hu,mul_assoc,Units.mul_inv,mul_one]
    _ = t*(s*↑u⁻¹) := by rw [hs,mul_assoc]

theorem constant_eval (F : O[X]) (x : Series) :
    (aeval x F).constantCoeff=F.eval x.constantCoeff := by
  let c : Series →ₐ[O] O :=
    { toRingHom := PowerSeries.constantCoeff
      commutes' := fun r => by change (PowerSeries.C r).constantCoeff=r; simp }
  exact (Polynomial.aeval_algHom_apply c x F).symm

/-- The factor left by subtracting the value at a scalar point evaluates
there to the ordinary derivative. -/
theorem divided_difference (F : O[X]) (a : O) :
    ∃ B : O[X], F-C (F.eval a)=(X-C a)*B ∧ B.eval a=F.derivative.eval a := by
  obtain ⟨B,hB⟩ := (X_sub_C_dvd_sub_C_eval : X-C a∣F-C (F.eval a))
  refine ⟨B,hB,?_⟩
  have H := congrArg (fun p : O[X] => p.derivative.eval a) hB
  simpa only [derivative_sub,derivative_mul,derivative_X,derivative_C,sub_zero,
    eval_sub,eval_X,eval_C,eval_mul,eval_add,eval_one,sub_self,zero_mul,one_mul,add_zero] using H.symm

def localPointIdeal (x y : Series) (a b : O) : Ideal Disk :=
  Ideal.span {includeSeries (x-PowerSeries.C a),includeSeries (y-PowerSeries.C b)}

/-- In the ordinary disk the first generator already is the parameter
difference. Smoothness makes the second generator a multiple of it. -/
theorem ordinary_point_ideal {F : O[X]} {x y : Series} {a b q : O}
    (curve : y^2=aeval x F) (point : b^2=F.eval a)
    (unit : IsUnit (y.constantCoeff+b)) (parameter : x-PowerSeries.C a=T-PowerSeries.C q) :
    localPointIdeal x y a b=scalarIdeal (factor q) := by
  obtain ⟨B,relation,_⟩ := divided_difference F a
  have E : y^2-(PowerSeries.C b)^2=(x-PowerSeries.C a)*aeval x B := by
    have H := congrArg (aeval x) relation
    simpa only [map_sub,map_mul,aeval_X,aeval_C,show ∀ z : O,
      algebraMap O Series z=PowerSeries.C z from fun _ => rfl,←curve,←point,map_pow] using H
  have hU : IsUnit (y+PowerSeries.C b) := PowerSeries.isUnit_iff_constantCoeff.mpr
    (by simpa only [map_add,PowerSeries.constantCoeff_C] using unit)
  have hv : x-PowerSeries.C a∣y-PowerSeries.C b := by
    apply rhs_divides_of_mul_unit hU
    refine ⟨aeval x B,?_⟩
    linear_combination E
  simp only [localPointIdeal,scalarIdeal,factor,←parameter]
  exact span_pair_left (map_dvd includeSeries hv)

/-- This argument also applies in the reciprocal chart at infinity, with
abscissa $1/x$ and ordinate $y/x^3$. -/
theorem branch_point_ideal {F : O[X]} {x y : Series} {a b q : O}
    (curve : y^2=aeval x F) (point : b^2=F.eval a)
    (same : residue7 x.constantCoeff=residue7 a) (simple : IsUnit (F.derivative.eval a))
    (parameter : y-PowerSeries.C b=T-PowerSeries.C q) :
    localPointIdeal x y a b=scalarIdeal (factor q) := by
  obtain ⟨B,relation,fiber⟩ := divided_difference F a
  have E : y^2-(PowerSeries.C b)^2=(x-PowerSeries.C a)*aeval x B := by
    have H := congrArg (aeval x) relation
    simpa only [map_sub,map_mul,aeval_X,aeval_C,show ∀ z : O,
      algebraMap O Series z=PowerSeries.C z from fun _ => rfl,←curve,←point,map_pow] using H
  have U : IsUnit (aeval x B) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [constant_eval]
    apply unit_of_residue
    rw [←eval_map_apply residue7,same,eval_map_apply,fiber]
    exact (simple.map residue7).ne_zero
  have hx : y-PowerSeries.C b∣x-PowerSeries.C a := by
    apply rhs_divides_of_mul_unit U
    refine ⟨y+PowerSeries.C b,?_⟩
    linear_combination -E
  simp only [localPointIdeal,scalarIdeal,factor,←parameter]
  exact span_pair_right (map_dvd includeSeries hx)

theorem point_ideal_away_x (x y : Series) (a b : O)
    (different : residue7 x.constantCoeff≠residue7 a) :
    localPointIdeal x y a b=⊤ := by
  have U : IsUnit (x-PowerSeries.C a) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply unit_of_residue
    simpa only [map_sub,PowerSeries.constantCoeff_C,sub_ne_zero] using different
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp))
    (U.map includeSeries)

theorem point_ideal_away_y (x y : Series) (a b : O)
    (different : residue7 y.constantCoeff≠residue7 b) :
    localPointIdeal x y a b=⊤ := by
  have U : IsUnit (y-PowerSeries.C b) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply unit_of_residue
    simpa only [map_sub,PowerSeries.constantCoeff_C,sub_ne_zero] using different
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp))
    (U.map includeSeries)

#print axioms scalar_integral
#print axioms ordinary_point_ideal
#print axioms branch_point_ideal
#print axioms point_ideal_away_x
end
end MagicSquareCenter.MixedAbelDiskDivisor
