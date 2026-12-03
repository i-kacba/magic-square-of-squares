import MagicSquareResearch.MixedAbelSpecializationFunction
import MagicSquareResearch.MixedAbelSpecializationAnchorParameters
import MagicSquareResearch.MixedAbelSpecializationReciprocal

/-! The same normalized principal function supplies the Weierstrass inputs
at the two anchor parameters and at both choices of the moving disk. -/
namespace MagicSquareCenter.MixedAbelSpecialization

open Polynomial MixedAbelKernel
open MixedCantorGeometry (Affine)
open MixedAbelRelation (anchor diskDivisor)
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FractionRing Generic
local notation "T" => (PowerSeries.X : O⟦X⟧)
local notation "j" => algebraMap Integral Generic
local notation "i" => algebraMap Generic F

/-- Inputs for the prepared fraction `(a − c b)/(c b)`, using `d` as
the numerator after division by seven. -/
def PreparedAt (c : Oˣ) (a b d : O⟦X⟧) : Prop :=
  a-PowerSeries.C (c : O)*b=PowerSeries.C (7 : O)*d ∧
  (PowerSeries.C (c : O)*b).map (IsLocalRing.residue O)≠0

private theorem prepared_of_denominator {c : Oˣ} {a b d : O⟦X⟧}
    (h : a-PowerSeries.C (c : O)*b=PowerSeries.C (7 : O)*d)
    (hb : b.map (IsLocalRing.residue O)≠0) : PreparedAt c a b d := by
  refine ⟨h,?_⟩
  rw [map_mul]
  exact mul_ne_zero ((c.isUnit.map PowerSeries.C).map
    (PowerSeries.map (IsLocalRing.residue O))).ne_zero hb

/-- A common scalar and fraction work in all the charts. In the reciprocal
chart use any common reflection width large enough for both coordinate
polynomials, as in `reciprocalEvaluation_matches`. -/
theorem specialize_abel_for_disk_charts {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (disk : if atZero then 7∣x.num.natAbs else 7∣x.den)
    (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f =
      (diskDivisor h atZero)^m) :
    ∃ (s : Kˣ) (a b d : Integral) (c : Oˣ),
      rationalFunctionToGeneric (f : FractionRing Affine) =
        i (base (C (s : K))) * (i (j a) / i (j b)) ∧
      reduction b≠0 ∧ a-base (C (c : O))*b=uniformizer*d ∧
      (∀ {u : O⟦X⟧}
        (eq : aeval u (MixedChabautyDisk.zeroPolynomial O)=T^2),
        PreparedAt c (evaluateCoordinates (zero_chart_equation eq) a)
          (evaluateCoordinates (zero_chart_equation eq) b)
          (evaluateCoordinates (zero_chart_equation eq) d)) ∧
      (∀ {v : O⟦X⟧}
        (_ : aeval v (MixedChabautyDisk.infinityPolynomial O)=T^2) (N : ℕ),
        PreparedAt c (reciprocalEvaluation N a v T)
          (reciprocalEvaluation N b v T) (reciprocalEvaluation N d v T)) ∧
      (∀ {P : DiskPair} (S : SeriesAt P),
        PreparedAt c (evaluateCoordinates (ordinary_anchor_equation S) a)
          (evaluateCoordinates (ordinary_anchor_equation S) b)
          (evaluateCoordinates (ordinary_anchor_equation S) d) ∧
        PreparedAt c (evaluateCoordinates (branch_anchor_equation S) a)
          (evaluateCoordinates (branch_anchor_equation S) b)
          (evaluateCoordinates (branch_anchor_equation S) d)) := by
  obtain ⟨s,a,b,_,hb,repr,assoc,_⟩ := specialize_abel_function h atZero disk m n f rel
  obtain ⟨c,d,H⟩ := subtract_residue_constant assoc
  refine ⟨s,a,b,d,c,repr,hb,H,?_,?_,?_⟩
  · intro u eq
    exact prepared_of_denominator (affine_adjusted_numerator _ H)
      (zero_disk_denominator_nonzero (zero_chart_equation eq) hb)
  · intro v eq N
    exact prepared_of_denominator (reciprocal_adjusted_numerator N H)
      (infinity_denominator_nonzero eq.symm N hb)
  · intro P S
    exact ⟨prepared_of_denominator (affine_adjusted_numerator _ H)
      (ordinary_anchor_denominator_nonzero S hb),
      prepared_of_denominator (affine_adjusted_numerator _ H)
        (branch_anchor_denominator_nonzero S hb)⟩

#print axioms specialize_abel_for_disk_charts

end
end MagicSquareCenter.MixedAbelSpecialization

