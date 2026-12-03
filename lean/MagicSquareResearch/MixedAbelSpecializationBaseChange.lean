import MagicSquareResearch.MixedAbelSpecializationRelation
import MagicSquareResearch.MixedAbelSpecializationLocal
import MagicSquareResearch.MixedAbelSpecializationCharts

/-! Base change of the actual rational principal relation to the generic
seven-adic affine ring, with primitive numerator and denominator. -/
namespace MagicSquareCenter.MixedAbelSpecialization

open Polynomial MixedCantorLog
open MixedCantorGeometry (Affine mumford)
open MixedAbelRelation (anchor diskDivisor)
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "K" => ℚ_[7]
local notation "F" => FractionRing Generic
private abbrev castQ : ℚ →+* K := Rat.castHom K

private theorem curve_map : curve.map castQ = modelPolynomial K := by
  rw [show curve = modelPolynomial ℚ by unfold modelPolynomial; polynomial_identity,
    map_modelPolynomial]

def rationalToGeneric : Affine →+* Generic where
  toFun z := ⟨z.re.map castQ,z.im.map castQ⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := QuadraticAlgebra.ext (Polynomial.map_one castQ) (Polynomial.map_zero castQ)
  map_add' x y := by apply QuadraticAlgebra.ext <;> simp
  map_mul' x y := by apply QuadraticAlgebra.ext <;> simp [curve_map]

theorem rationalToGeneric_injective : Function.Injective rationalToGeneric := by
  intro x y eq
  apply QuadraticAlgebra.ext
  · exact Polynomial.map_injective castQ Rat.cast_injective (congrArg QuadraticAlgebra.re eq)
  · exact Polynomial.map_injective castQ Rat.cast_injective (congrArg QuadraticAlgebra.im eq)

@[simp] theorem rationalToGeneric_base (p : ℚ[X]) :
    rationalToGeneric (MixedCantorGeometry.base p) = base (p.map castQ) := by
  apply QuadraticAlgebra.ext <;> simp [rationalToGeneric,MixedCantorGeometry.base]

@[simp] theorem rationalToGeneric_Y :
    rationalToGeneric MixedCantorGeometry.Y = Y := by
  apply QuadraticAlgebra.ext <;> simp [rationalToGeneric,MixedCantorGeometry.Y,Y]

theorem rational_mumford_generic (A : Chart) :
    (mumford A).map rationalToGeneric = chartIdeal (A.u.map castQ) (A.v.map castQ) := by
  simp only [mumford,MixedCantorGeometry.pair,chartIdeal,Ideal.map_span,Set.image_pair,
    rationalToGeneric_base,rationalToGeneric_Y,map_sub]

def rationalFunctionToGeneric : FractionRing Affine →+* F :=
  IsFractionRing.lift (g := (algebraMap Generic F).comp rationalToGeneric)
    ((IsFractionRing.injective Generic F).comp rationalToGeneric_injective)

private theorem function_map (x : Affine) :
    rationalFunctionToGeneric (algebraMap Affine (FractionRing Affine) x) =
      algebraMap Generic F (rationalToGeneric x) := by
  rw [rationalFunctionToGeneric,IsFractionRing.lift_algebraMap]
  rfl

/-- The nonzero function in the actual Abel relation is a scalar times a
primitive fraction, and its cleared ideal equality holds on the generic
seven-adic chart for that very fraction. -/
theorem normalize_abel_relation {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f =
      (diskDivisor h atZero)^m) :
    ∃ (c : Kˣ) (a b : Integral), reduction a≠0 ∧ reduction b≠0 ∧
      rationalFunctionToGeneric (f : FractionRing Affine) =
        algebraMap Generic F (base (C (c : K))) *
          (algebraMap Generic F (algebraMap Integral Generic a) /
            algebraMap Generic F (algebraMap Integral Generic b)) ∧
      Ideal.span {algebraMap Integral Generic a} *
        (rationalLeft x y atZero m n).map rationalToGeneric =
      Ideal.span {algebraMap Integral Generic b} *
        (rationalRight x y atZero m n).map rationalToGeneric := by
  obtain ⟨p,q,qn,repr,clear⟩ := clear_rational_relation h atZero m n f rel
  have pn : p≠0 := by
    intro hz
    exact f.ne_zero (by simp [repr,hz])
  have map_ne {r : Affine} (rn : r≠0) : rationalToGeneric r ≠ 0 := by
    simpa only [map_zero] using rationalToGeneric_injective.ne rn
  obtain ⟨u,a,ha,A⟩ := normalize_generic_element (map_ne pn)
  obtain ⟨v,b,hb,B⟩ := normalize_generic_element (map_ne qn)
  let scalar : K →+* Generic := base.comp C
  have unit (t : Kˣ) : IsUnit (base (C (t : K)) : Generic) := t.isUnit.map scalar
  refine ⟨u/v,a,b,ha,hb,?_,?_⟩
  · rw [repr,map_div₀,function_map,function_map,A,B,map_mul,map_mul,mul_div_mul_comm]
    let φ := (algebraMap Generic F).comp scalar
    change φ (u : K)/φ (v : K)*_ = φ ((u/v : Kˣ) : K)*_
    rw [Units.val_div_eq_div_val,map_div₀]
  · have E := congrArg (Ideal.map rationalToGeneric) clear
    simp only [Ideal.map_mul,Ideal.map_span,Set.image_singleton] at E
    rw [A,B,Ideal.span_singleton_mul_left_unit (unit u),
      Ideal.span_singleton_mul_left_unit (unit v)] at E
    exact E

#print axioms rational_mumford_generic
#print axioms normalize_abel_relation

end
end MagicSquareCenter.MixedAbelSpecialization

