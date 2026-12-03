import MagicSquareResearch.MixedAbelIdenticalFractionFinite
import MagicSquareResearch.MixedAbelDiskDivisorInfinity

/-! The common reciprocal power cancels in the very same fraction field
used for the divisor calculation at infinity. -/
namespace MagicSquareCenter.MixedAbelIdenticalFraction

open Polynomial MixedAbelDiskDivisor MixedAbelKernel
open MixedAbelSpecialization
open MixedCantorGeometry (Affine)
open MixedCantorLog (LocalPair seed curve)
open MixedAbelRelation (anchor diskDivisor)
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "L" => FunctionField
local notation "G" => FractionRing Generic
local notation "j" => algebraMap Integral Generic
local notation "i" => algebraMap Generic G
local notation "T" => (PowerSeries.X : Series)
local instance : Algebra O L :=
  (ofScalar.comp (PadicInt.Coe.ringHom : O →+* K)).toAlgebra

private abbrev xAt (S : InfinityChart) : L := puncturedFunction (xInfinity S)
private abbrev yAt (S : InfinityChart) : L := puncturedFunction (yInfinity S)

private theorem infinity_rational_eval (S : InfinityChart) (p : ℚ[X]) :
    puncturedFunction (evalInfinity S p) =
      p.eval₂ (ofScalar.comp (Rat.castHom K)) (xAt S) := by
  change puncturedFunction (p.eval₂ scIn (xInfinity S)) = _
  rw [hom_eval₂]
  congr 1
  apply RingHom.ext
  intro a
  exact punctured_function_include (rationalScalar a)

private theorem infinity_restrict_coordinates (S : InfinityChart) (a : Affine) :
    puncturedFunction (restrictInfinity S a) =
      a.re.eval₂ (ofScalar.comp (Rat.castHom K)) (xAt S) +
        a.im.eval₂ (ofScalar.comp (Rat.castHom K)) (xAt S)*yAt S := by
  have E : restrictInfinity S a = evalInfinity S a.re +
      evalInfinity S a.im*yInfinity S := by
    change evalInfinity S a.re*1+evalInfinity S a.im*yInfinity S = _
    rw [mul_one]
  rw [E,map_add,map_mul,infinity_rational_eval,infinity_rational_eval]

private theorem infinity_model (S : InfinityChart) :
    (yAt S)^2 = (modelPolynomial K).eval₂ ofScalar (xAt S) := by
  apply eval_model_of_rational
  let r := ofScalar.comp (Rat.castHom K)
  have y : puncturedFunction (restrictInfinity S MixedCantorGeometry.Y) = yAt S := by
    rw [infinity_restrict_coordinates]
    change (0 : ℚ[X]).eval₂ r (xAt S)+(1 : ℚ[X]).eval₂ r (xAt S)*yAt S=yAt S
    simp
  have p : puncturedFunction (restrictInfinity S (MixedCantorGeometry.base curve)) =
      curve.eval₂ r (xAt S) := by
    rw [infinity_restrict_coordinates]
    change curve.eval₂ r (xAt S)+(0 : ℚ[X]).eval₂ r (xAt S)*yAt S=_
    simp
  have E := congrArg (puncturedFunction.comp (restrictInfinity S)) MixedCantorGeometry.Y_mul_Y
  simpa only [map_mul,RingHom.comp_apply,y,p,pow_two] using E

private theorem infinity_restrict (S : InfinityChart) (a : Affine) :
    puncturedFunction (restrictInfinity S a) =
      evalAt (xAt S) (yAt S) (infinity_model S) (rationalToGeneric a) := by
  rw [evalAt_rational,infinity_restrict_coordinates]

private theorem infinity_vx (S : InfinityChart) : ofSeries S.v * xAt S=1 := by
  have E := congrArg puncturedFunction (vx S)
  simpa only [map_mul,map_one,psIn,RingHom.comp_apply,punctured_function_include] using E

private theorem infinity_v_nonzero (S : InfinityChart) : ofSeries S.v≠0 := by
  intro H
  exact zero_ne_one (by simpa only [H,zero_mul] using infinity_vx S)

private theorem infinity_x (S : InfinityChart) : xAt S=(ofSeries S.v)⁻¹ := by
  rw [←one_div]
  exact (eq_div_iff (infinity_v_nonzero S)).mpr
    (by rw [mul_comm,infinity_vx])

private theorem infinity_y (S : InfinityChart) : yAt S=ofSeries T/(ofSeries S.v)^3 := by
  change puncturedFunction (psIn T * (xInfinity S)^3)=_
  rw [map_mul,map_pow,show puncturedFunction (psIn T)=ofSeries T from
    punctured_function_include (includeSeries T),show puncturedFunction (xInfinity S)=xAt S from rfl,
    infinity_x,inv_pow,←div_eq_mul_inv]

/-- Reflection on an actual infinity chart multiplies the restricted
integral coordinate by the indicated reciprocal power in the disk field. -/
theorem infinity_reflect (S : InfinityChart) (N : ℕ) (a : Integral)
    (re : a.re.natDegree≤N+3) (im : a.im.natDegree≤N) :
    ofSeries (reciprocalEvaluation N a S.v T) =
      (ofSeries S.v)^(N+3)*evalAt (xAt S) (yAt S) (infinity_model S) (j a) := by
  rw [evalAt_integral,infinity_x,infinity_y]
  have E : ofSeries (reciprocalEvaluation N a S.v T) =
      reciprocalEvaluation N a (ofSeries S.v) (ofSeries T) := by
    simp only [reciprocalEvaluation,map_add,map_mul,series_aeval]
  rw [E,reciprocalEvaluation_matches (infinity_v_nonzero S) N a re im]

private theorem infinity_evaluation_injective (S : InfinityChart) :
    Function.Injective (evalAt (xAt S) (yAt S) (infinity_model S)) := by
  apply eval_injective
  intro a ha E
  let N := max a.re.natDegree a.im.natDegree
  have h := infinity_reflect S N a ((le_max_left ..).trans (Nat.le_add_right ..)) (le_max_right ..)
  rw [E,mul_zero] at h
  have A := ofSeries_injective (h.trans (map_zero ofSeries).symm)
  exact (infinity_denominator_nonzero S.equation.symm N ha) (by rw [A,map_zero])

private theorem infinity_ring_injective (S : InfinityChart) :
    Function.Injective (puncturedFunction.comp (restrictInfinity S)) := by
  intro a b E
  apply rationalToGeneric_injective
  apply infinity_evaluation_injective S
  rw [←infinity_restrict,←infinity_restrict]
  exact E

/-- Extension of the existing punctured chart restriction to the disk
fraction field. -/
def reciprocalFunction (S : InfinityChart) : FractionRing Affine →+* L :=
  IsFractionRing.lift (infinity_ring_injective S)

theorem reciprocalFunction_apply (S : InfinityChart) (a : Affine) :
    reciprocalFunction S (algebraMap Affine (FractionRing Affine) a) =
      puncturedFunction (restrictInfinity S a) :=
  IsFractionRing.lift_algebraMap (infinity_ring_injective S) _

/-- An infinity function restriction built from the same punctured chart
agrees with this extension. -/
theorem reciprocalFunction_unique (S : InfinityChart) (r : FractionRing Affine →+* L)
    (restricts : ∀ a : Affine, r (algebraMap Affine (FractionRing Affine) a) =
      puncturedFunction (restrictInfinity S a)) : reciprocalFunction S = r :=
  IsFractionRing.ringHom_ext (A := Affine)
    (fun a => (reciprocalFunction_apply S a).trans (restricts a).symm)

/-- The reflected fraction at infinity is the restriction of the same
normalized function used in the divisor computation. -/
theorem infinity_prepared_fraction (S : InfinityChart) (N : ℕ)
    {f : FractionRing Affine} {s : Kˣ} {c : Oˣ} {a b d : Integral}
    (ar : a.re.natDegree≤N+3) (ai : a.im.natDegree≤N)
    (br : b.re.natDegree≤N+3) (bi : b.im.natDegree≤N)
    (repr : rationalFunctionToGeneric f = i (base (C (s : K))) * (i (j a) / i (j b)))
    (input : PreparedAt c (reciprocalEvaluation N a S.v T)
      (reciprocalEvaluation N b S.v T) (reciprocalEvaluation N d S.v T)) :
    PreparedFraction (reciprocalFunction S f / ofScalar ((s : K) * ((c : O) : K)) - 1)
      (reciprocalEvaluation N a S.v T-PowerSeries.C (c : O)*reciprocalEvaluation N b S.v T)
      (PowerSeries.C (c : O)*reciprocalEvaluation N b S.v T) := by
  apply prepare_same_fraction input
  have E := normalized_pullback _ (infinity_evaluation_injective S) _
    (fun p => (reciprocalFunction_apply S p).trans (infinity_restrict S p)) repr
  rw [evalAt_base] at E
  rw [infinity_reflect S N a ar ai,infinity_reflect S N b br bi,
    mul_div_mul_left _ _ (pow_ne_zero _ (infinity_v_nonzero S))]
  exact E

private def coordinateWidth (a : Integral) : ℕ := max a.re.natDegree a.im.natDegree

/-- All four actual restrictions of the same Abel function, with a single
choice of constants and a common sufficient reflection width at infinity. -/
theorem abel_prepared_fractions {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (disk : if atZero then 7∣x.num.natAbs else 7∣x.den)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f =
      (diskDivisor h atZero)^m) :
    ∃ (s : Kˣ) (c : Oˣ) (a b : Integral) (N : ℕ),
      a.re.natDegree≤N+3 ∧ a.im.natDegree≤N ∧ b.re.natDegree≤N+3 ∧ b.im.natDegree≤N ∧
      (∀ (t : Series) (eq : aeval t (MixedChabautyDisk.zeroPolynomial O)=T^2),
        PreparedFraction (restrictFunction (zeroChart t eq) (zero_param t eq) f /
            ofScalar ((s : K) * ((c : O) : K)) - 1)
          (evaluateCoordinates (zero_chart_equation eq) a -
            PowerSeries.C (c : O)*evaluateCoordinates (zero_chart_equation eq) b)
          (PowerSeries.C (c : O)*evaluateCoordinates (zero_chart_equation eq) b)) ∧
      (∀ S : InfinityChart,
        PreparedFraction (reciprocalFunction S f / ofScalar ((s : K) * ((c : O) : K)) - 1)
          (reciprocalEvaluation N a S.v T-PowerSeries.C (c : O)*reciprocalEvaluation N b S.v T)
          (PowerSeries.C (c : O)*reciprocalEvaluation N b S.v T)) ∧
      (∀ (P : LocalPair seed 32 16 23 14) (ordinary : Bool),
        let S := anchorChart P ordinary
        PreparedFraction (restrictFunction S (anchor_has_parameter P ordinary) f /
            ofScalar ((s : K) * ((c : O) : K)) - 1)
          (evaluateCoordinates (finite_equation S) a -
            PowerSeries.C (c : O)*evaluateCoordinates (finite_equation S) b)
          (PowerSeries.C (c : O)*evaluateCoordinates (finite_equation S) b)) := by
  obtain ⟨s,a,b,d,c,repr,_,_,zero,infinity,anchors⟩ :=
    specialize_abel_for_disk_charts h atZero disk m n f rel
  let N := max (coordinateWidth a) (max (coordinateWidth b) (coordinateWidth d))
  have an : coordinateWidth a≤N := le_max_left ..
  have bn : coordinateWidth b≤N := (le_max_left ..).trans (le_max_right ..)
  have ar : a.re.natDegree≤N+3 := (le_max_left ..).trans (an.trans (Nat.le_add_right ..))
  have ai : a.im.natDegree≤N := (le_max_right ..).trans an
  have br : b.re.natDegree≤N+3 := (le_max_left ..).trans (bn.trans (Nat.le_add_right ..))
  have bi : b.im.natDegree≤N := (le_max_right ..).trans bn
  refine ⟨s,c,a,b,N,ar,ai,br,bi,?_,?_,?_⟩
  · intro t eq
    exact zero_prepared_fraction t eq repr (zero eq)
  · intro S
    exact infinity_prepared_fraction S N ar ai br bi repr (infinity S.equation N)
  · intro P ordinary
    exact anchor_prepared_fraction P ordinary repr (anchors (seriesAt (seedCenter P)))

#print axioms reciprocalFunction_unique
#print axioms infinity_reflect
#print axioms infinity_prepared_fraction
#print axioms abel_prepared_fractions

end
end MagicSquareCenter.MixedAbelIdenticalFraction

