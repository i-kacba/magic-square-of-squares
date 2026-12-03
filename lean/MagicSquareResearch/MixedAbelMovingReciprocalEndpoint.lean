import MagicSquareResearch.MixedAbelMovingReciprocal
import MagicSquareResearch.MixedAbelEndpointResidues
import MagicSquareResearch.MixedAbelActualExpansionsRelation

/-! The moving endpoint in the principal-divisor sum, in its actual disk notation. -/
namespace MagicSquareCenter.MixedAbelMovingReciprocal
open MixedAbelActualExpansions MixedAbelGlobalResidue MixedAbelDiskDivisor
open MixedAbelRelation (differential)
open MixedAbelSpecialization (modelPolynomial)
open MixedCantorGeometry (Affine)
open scoped PowerSeries LaurentSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "Q₇" => ℚ_[7]
variable {K : Type*} [Field K] [CharZero K] [Algebra Q₇ K]

theorem moving_centered_residue {x y : ℚ} (curve : y^2=x*MixedPairHalf.D x) (hx : 7∣x.den)
    (a b : O) (v W : O⟦X⟧) (form : differential false a b v W)
    (q : O) (hq : ‖q‖<1) (eq : (q:Q₇)=(y:Q₇)/(x:Q₇)^3)
    (B : K⟦X⟧) (yc : B.constantCoeff=(y:K)) (H : (ps B)^2=finite (x:K) (pRat (modelPolynomial K)))
    (f : FractionRing Affine) (c : Q₇ˣ) (N : ℕ) :
    algebraMap Q₇ K (centeredResidue (normalize c (targetFunction false form f)) W N q hq)=
      sheetResidue x a b B f (Units.map (algebraMap Q₇ K).toMonoidHom c) N := by
  have J := moving_log_residue_over curve hx a b v W form q hq eq B yc H f c N
  simp only [centeredResidue,MixedAbelActualExpansions.normalize,targetFunction,logDifferential,chart,
    MixedAbelIdenticalFraction.reciprocalFunction_eq_infinityFunction,Polynomial.aeval_def] at J ⊢
  refine Eq.trans ?_ J
  apply congrArg (fun t : FunctionField => algebraMap Q₇ K
    ((MixedAbelPolar.localExpansion q hq (t*frac (includeSeries W))).coeff (-1)))
  apply congrArg (fun i : ℚ →+* FunctionField => (MixedAbelBoundary.logPartial N).eval₂ i _)
  exact RingHom.ext_rat _ _

#print axioms moving_centered_residue
end
end MagicSquareCenter.MixedAbelMovingReciprocal
