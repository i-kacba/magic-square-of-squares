import MagicSquareResearch.MixedAbelMovingFibre
import MagicSquareResearch.MixedAbelCenteredCoefficientMap
import MagicSquareResearch.MixedAbelMovingReciprocalEndpoint
import MagicSquareResearch.MixedAbelGlobalDiskInfinityLog
import MagicSquareResearch.MixedAbelInactiveCentersZero

/-! The two endpoints of the reciprocal disk in the trace on the line. -/
namespace MagicSquareCenter.MixedAbelActualExpansions
open Polynomial MixedAbelGlobalResidue MixedAbelFibreSum MixedAbelTraceSupport MixedCantorGeometry
open MixedAbelGlobalDisk MixedAbelRelation MixedAbelDiskDivisor
open scoped PowerSeries LaurentSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FractionRing Affine

theorem infinity_residue_sum (a b : O) (v W : Series) (form : differential false a b v W)
    {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (hx : inDisk false x) (xn : x≠0)
    (m n : ℤ) (f : Fˣ) (rel : anchor^n*toPrincipalIdeal Affine F f=(diskDivisor h false)^m)
    (c : Kˣ) (E : ActualExpansion (normalize c (targetFunction false form f)) W m (parameter false x y))
    (j : ℕ) :
    let tr := (logApprox (f:F) c j).im * pRat (C (a:K)+C (b:K)*X)
    E.expansion.residue j = resFinite (x:K) tr + resFinite 0 tr + resInfinity tr := by
  intro tr
  let D := C (a:K)+C (b:K)*X
  have linear : pRat D=RatFunc.C (integralMap («K» := K) a)+RatFunc.C (integralMap («K» := K) b)*RatFunc.X := by
    simp only [D,pRat,map_add,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_X] <;> rfl
  let q := E.integralParameter
  have hq : ‖q‖<1 := E.surrounds.trans E.radius_lt_one
  obtain ⟨B,hB,BQ⟩ := MixedAbelMovingReciprocal.moving_sheet_exists («K» := K) h hx a b v W form
  have eq := MixedAbelMovingReciprocal.moving_centered_residue («K» := K) h hx a b v W form q hq E.parameter_eq B hB BQ (f:F) c j
  have full := moving_sheet_trace h false hx xn m n f rel B hB BQ c j D
  dsimp only at full
  rw [linear] at full
  have last : centeredResidue (normalize c (targetFunction false form f)) W j q hq = resFinite (x:K) tr := by
    change _ = resFinite (x:K) ((logApprox (f:F) c j).im*pRat D)
    rw [linear]
    exact eq.trans full
  have first := strict_infinity_disk_trace a b v W form (by simp) (f:F) c j
  dsimp only at first
  rw [←linear] at first
  have center : centeredResidue (normalize c (targetFunction false form f)) W j 0 (by simp) = resInfinity tr := by
    refine Eq.trans ?_ first
    unfold infinityLogDifferential
    rw [MixedAbelIdenticalFraction.reciprocalFunction_eq_infinityFunction]
    exact centeredResidue_eval₂ _ _ _ _ _ (MixedAbelIdenticalFraction.ofScalar.comp (Rat.castHom K))
  have inactive := MixedAbelInactiveCenters.inactive_zero_resFinite h hx m n f rel c j D
  rw [E.residue_at_endpoints j (moving_parameter_ne h xn false),center,last,show resFinite 0 tr=0 from inactive,add_zero,add_comm]

#print axioms infinity_residue_sum
end
end MagicSquareCenter.MixedAbelActualExpansions
