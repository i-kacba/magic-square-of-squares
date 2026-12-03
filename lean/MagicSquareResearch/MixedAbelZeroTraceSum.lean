import MagicSquareResearch.MixedAbelMovingFibre
import MagicSquareResearch.MixedAbelGlobalDiskZero
import MagicSquareResearch.MixedAbelCenteredCoefficientMap
import MagicSquareResearch.MixedAbelActualExpansionsRelation
import MagicSquareResearch.MixedAbelInactiveCentersInfinity

/-! The two endpoints of the zero disk in the trace on the line. -/
namespace MagicSquareCenter.MixedAbelActualExpansions
open Polynomial MixedAbelGlobalResidue MixedAbelFibreSum MixedAbelTraceSupport MixedCantorGeometry
open MixedAbelGlobalDisk MixedAbelRelation MixedAbelDiskDivisor
open scoped PowerSeries LaurentSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FractionRing Affine

theorem zero_residue_sum (a b : O) (v W : Series) (form : differential true a b v W)
    {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (hx : inDisk true x) (xn : x≠0)
    (m n : ℤ) (f : Fˣ) (rel : anchor^n*toPrincipalIdeal Affine F f=(diskDivisor h true)^m)
    (c : Kˣ) (E : ActualExpansion (normalize c (targetFunction true form f)) W m (parameter true x y))
    (j : ℕ) :
    let tr := (logApprox (f:F) c j).im * pRat (C (a:K)+C (b:K)*X)
    E.expansion.residue j = resFinite (x:K) tr + resFinite 0 tr + resInfinity tr := by
  intro tr
  let D := C (a:K)+C (b:K)*X
  have linear : pRat D=RatFunc.C (integralMap («K» := K) a)+RatFunc.C (integralMap («K» := K) b)*RatFunc.X := by
    simp only [D,pRat,map_add,map_mul,RatFunc.algebraMap_C,RatFunc.algebraMap_X] <;> rfl
  let q := E.integralParameter
  have qy : (q:K)=(y:K) := E.parameter_eq
  have hq : ‖q‖<1 := E.surrounds.trans E.radius_lt_one
  have actual (p : O) (hp : ‖p‖<1) :
      centeredResidue (normalize c (targetFunction true form f)) W j p hp =
        residue (MixedAbelPolar.localExpansion p hp (zeroLogDifferential form (f:F) c j)) :=
    centeredResidue_eval₂ _ _ _ _ _ (MixedAbelIdenticalFraction.ofScalar.comp (Rat.castHom K))
  have eq := zero_disk_rational_trace h hx xn m n f rel a b v W form q hq qy c j
  dsimp only at eq
  rw [←linear] at eq
  have last : centeredResidue (normalize c (targetFunction true form f)) W j q hq = resFinite (x:K) tr :=
    (actual q hq).trans eq
  have first := zero_disk_center_residue a b v W form (by simp) (f:F) c j
  dsimp only at first
  rw [←linear] at first
  have center : centeredResidue (normalize c (targetFunction true form f)) W j 0 (by simp) = resFinite 0 tr := (actual 0 _).trans first
  have inactive := MixedAbelInactiveCenters.inactive_infinity_resInfinity h m n f rel c j (a:K) (b:K)
  rw [E.residue_at_endpoints j (moving_parameter_ne h xn true),center,last,show resInfinity tr=0 from inactive,add_zero,add_comm]

#print axioms zero_residue_sum
end
end MagicSquareCenter.MixedAbelActualExpansions
