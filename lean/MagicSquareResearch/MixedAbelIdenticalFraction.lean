import MagicSquareResearch.MixedAbelDiskDivisorFinite
import MagicSquareResearch.MixedAbelSpecializationPreparedInputs
import MagicSquareResearch.MixedAbelPreparedBounds

/-! Compare the rational restriction with integral coordinate evaluation. -/
namespace MagicSquareCenter.MixedAbelIdenticalFraction

open Polynomial MixedAbelDiskDivisor
open MixedAbelSpecialization
open MixedCantorGeometry (Affine)
open MixedCantorLog (curve)
open scoped PowerSeries
open Filter Topology MixedAbelBoundary MixedAbelPrepared
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "L" => FunctionField
local notation "G" => FractionRing Generic
local notation "j" => algebraMap Integral Generic
local notation "i" => algebraMap Generic G
local notation "inc" => (PadicInt.Coe.ringHom : O →+* K)

abbrev ofSeries : Series →+* L := (algebraMap Disk L).comp includeSeries
abbrev ofScalar : K →+* L := (algebraMap Disk L).comp scalar

theorem ofSeries_injective : Function.Injective ofSeries :=
  (IsFractionRing.injective Disk L).comp includeSeries_injective

theorem scalar_series (c : O) : ofScalar (c : K) = ofSeries (PowerSeries.C c) := by
  exact congrArg (algebraMap Disk L) (scalar_integral c)

-- This instance uses the same constant scalars as the disk restriction.
local instance : Algebra O L := (ofScalar.comp inc).toAlgebra

theorem series_aeval (x : Series) (p : O[X]) :
    ofSeries (aeval x p) = aeval (ofSeries x) p := by
  simp only [aeval_def,hom_eval₂,PowerSeries.algebraMap_eq]
  congr 1
  apply RingHom.ext
  intro c
  exact (scalar_series c).symm

def evalAt (u v : L) (eq : v^2 = (modelPolynomial K).eval₂ ofScalar u) :
    Generic →+* L :=
  letI : Algebra K[X] L := (eval₂RingHom ofScalar u).toAlgebra
  (QuadraticAlgebra.lift (R:=K[X]) (a:=modelPolynomial K) (b:=0) ⟨v,by
    change v*v=(modelPolynomial K).eval₂ ofScalar u*1+(0 : K[X]).eval₂ ofScalar u*v
    simpa only [pow_two,eval₂_zero,mul_one,zero_mul,add_zero] using eq⟩).toRingHom

theorem evalAt_coordinates {u v : L} (eq : v^2 = (modelPolynomial K).eval₂ ofScalar u)
    (a : Generic) :
    evalAt u v eq a = a.re.eval₂ ofScalar u + a.im.eval₂ ofScalar u * v := by
  change _ * 1 + _ * v = _
  rw [mul_one]
  rfl

theorem evalAt_base {u v : L} (eq : v^2 = (modelPolynomial K).eval₂ ofScalar u) (s : K) :
    evalAt u v eq (base (C s)) = ofScalar s := by
  rw [evalAt_coordinates]
  simp

theorem evalAt_integral {u v : L} (eq : v^2 = (modelPolynomial K).eval₂ ofScalar u)
    (a : Integral) :
    evalAt u v eq (j a) = aeval u a.re + aeval u a.im * v := by
  rw [evalAt_coordinates]
  change ((a.re.map inc).eval₂ ofScalar u) + ((a.im.map inc).eval₂ ofScalar u)*v = _
  simp only [eval₂_map,aeval_def]
  rfl

theorem evalAt_rational {u v : L} (eq : v^2 = (modelPolynomial K).eval₂ ofScalar u)
    (a : Affine) :
    evalAt u v eq (rationalToGeneric a) =
      a.re.eval₂ (ofScalar.comp (Rat.castHom K)) u +
        a.im.eval₂ (ofScalar.comp (Rat.castHom K)) u * v := by
  rw [evalAt_coordinates]
  change (a.re.map _).eval₂ _ _ + (a.im.map (Rat.castHom K)).eval₂ _ _ * v = _
  simp only [eval₂_map]

theorem eval_model_of_rational {u v : L} (h : v^2 = curve.eval₂ (ofScalar.comp (Rat.castHom K)) u) :
    v^2 = (modelPolynomial K).eval₂ ofScalar u := by
  have E : curve = modelPolynomial ℚ := by unfold modelPolynomial; polynomial_identity
  rwa [←map_modelPolynomial (Rat.castHom K),←E,eval₂_map]

theorem eval_injective (e : Generic →+* L)
    (primitive : ∀ a : Integral, reduction a ≠ 0 → e (j a) ≠ 0) : Function.Injective e := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  by_contra nz
  obtain ⟨c,a,ha,E⟩ := normalize_generic_element nz
  rw [E,map_mul] at hz
  exact (mul_ne_zero
    ((c.isUnit.map ((base : K[X] →+* Generic).comp C)).map e).ne_zero
    (primitive a ha)) hz

/-- Two restrictions agreeing on affine coordinates agree on the rational
function itself. The generic-ring lift only uses injectivity on primitive
integral coordinates. -/
theorem normalized_pullback (e : Generic →+* L) (en : Function.Injective e)
    (r : FractionRing Affine →+* L)
    (commute : ∀ a : Affine, r (algebraMap Affine (FractionRing Affine) a) =
      e (rationalToGeneric a))
    {f : FractionRing Affine} {s : Kˣ} {a b : Integral}
    (repr : rationalFunctionToGeneric f = i (base (C (s : K))) * (i (j a) / i (j b))) :
    r f = e (base (C (s : K))) * (e (j a) / e (j b)) := by
  let ext : G →+* L := IsFractionRing.lift en
  have H : ext.comp rationalFunctionToGeneric = r := by
    apply IsFractionRing.ringHom_ext (A := Affine)
    intro x
    rw [RingHom.comp_apply,rationalFunctionToGeneric,IsFractionRing.lift_algebraMap]
    change ext (i (rationalToGeneric x)) = _
    rw [IsFractionRing.lift_algebraMap en,commute]
  have E := congrArg ext repr
  rw [←RingHom.comp_apply,H,map_mul,map_div₀] at E
  simpa only [ext,IsFractionRing.lift_algebraMap] using E

/-- The prepared fraction and its coefficient bounds for the given disk
function in the fraction field. -/
def PreparedFraction (q : L) (A B : Series) : Prop :=
  q = ofSeries A / ofSeries B ∧
  ∃ (P : O[X]) (F v : Series) (R : ℝ),
    P.IsDistinguishedAt (IsLocalRing.maximalIdeal O) ∧ B*F=A*(P:Series) ∧
    q=ofSeries F / ofSeries (P:Series) ∧ (P.reverse:Series)*v=1 ∧
    0<R ∧ R<1 ∧ gaussBound (quotientCoeff P.natDegree F v) R (1/2) ∧
    Tendsto (fun k : ℤ => ‖quotientCoeff P.natDegree F v k‖*R^k) cofinite (𝓝 0)

/-- Normalize by the residue unit, apply the bound to the same numerator
and denominator, and identify the prepared fraction in the disk field. -/
theorem prepare_same_fraction {q : L} {s : Kˣ} {c : Oˣ} {a b d : Series}
    (input : PreparedAt c a b d)
    (E : q = ofScalar (s : K) * (ofSeries a / ofSeries b)) :
    PreparedFraction (q / ofScalar ((s : K) * ((c : O) : K)) - 1)
      (a-PowerSeries.C (c : O)*b) (PowerSeries.C (c : O)*b) := by
  let A := a-PowerSeries.C (c : O)*b
  let B := PowerSeries.C (c : O)*b
  have Bn : B ≠ 0 := fun h => input.2 (by rw [show PowerSeries.C (c : O)*b=B from rfl,h,map_zero])
  have b0 : b ≠ 0 := fun h => Bn (by simp [B,h])
  have bn : ofSeries b ≠ 0 := by simpa only [map_zero] using ofSeries_injective.ne b0
  have sn : ofScalar (s : K) ≠ 0 := (s.isUnit.map ofScalar).ne_zero
  have cn : ofSeries (PowerSeries.C (c : O)) ≠ 0 :=
    ((c.isUnit.map PowerSeries.C).map ofSeries).ne_zero
  have H : q / ofScalar ((s : K) * ((c : O) : K)) - 1 = ofSeries A / ofSeries B := by
    rw [E,map_mul,scalar_series]
    simp only [A,B,map_sub,map_mul]
    field_simp
  obtain ⟨P,F,v,R,hP,e,inv,r0,r1,bound,tail⟩ :=
    small_fraction_circle A B d input.1 input.2
  have pn : ofSeries (P:Series) ≠ 0 := by
    suffices h : (P:Series) ≠ 0 by simpa only [map_zero] using ofSeries_injective.ne h
    intro z
    have H := congrArg PowerSeries.constantCoeff (show (P.reverse:Series)*v=1 from inv)
    have p0 : P = 0 := (Polynomial.coe_injective O) (by simpa only [Polynomial.coe_zero] using z)
    simp [p0] at H
  have bn' : ofSeries B ≠ 0 := by simpa only [map_zero] using ofSeries_injective.ne Bn
  have prepared : ofSeries A / ofSeries B = ofSeries F / ofSeries (P:Series) := by
    apply (div_eq_div_iff bn' pn).mpr
    simpa only [map_mul,mul_comm (ofSeries B)] using (congrArg ofSeries e).symm
  exact ⟨H,P,F,v,R,hP,e,H.trans prepared,inv,r0,r1,bound,tail⟩

#print axioms normalized_pullback
#print axioms prepare_same_fraction

end
end MagicSquareCenter.MixedAbelIdenticalFraction

