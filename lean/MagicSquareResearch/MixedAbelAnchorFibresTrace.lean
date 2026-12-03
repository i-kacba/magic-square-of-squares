import MagicSquareResearch.MixedAbelAnchorFibresPoints
import MagicSquareResearch.MixedAbelTraceSupportSheet

/-! The opposite sheet vanishes at each of the four anchor fibres. -/
namespace MagicSquareCenter.MixedAbelAnchorFibres

open Polynomial MixedAbelDiskDivisor MixedAbelGlobalResidue
open MixedAbelActualExpansions MixedAbelRelation MixedAbelTraceSupport
open MixedCantorLog (LocalPair seed eleven)
open MixedCantorGeometry (Affine)
open scoped PowerSeries LaurentSeries

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FractionRing Affine

/-- Each anchor contribution is exactly one residue of the rational
differential obtained by tracing the actual finite logarithm. -/
theorem anchor_trace
    (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    (ordinary atEleven : Bool) (a b : O) (c : Kˣ) (N : ℕ)
    {x y : ℚ} (h : y^2 = x * MixedPairHalf.D x) (z : Bool) (hx : inDisk z x)
    (m n : ℤ) (f : Fˣ)
    (rel : anchor^n * toPrincipalIdeal Affine F f = (diskDivisor h z)^m) :
    let q := displacement P Q ordinary atEleven
    let x₀ := (abscissa P Q ordinary atEleven : K)
    logResidue (anchorFunction P ordinary) q (displacement_small P Q ordinary atEleven)
      (anchorForm P a b ordinary) c N f =
      resFinite x₀ ((logApprox (f : F) c N).im * pRat (C (a : K) + C (b : K) * X)) := by
  let x₀ := (abscissa P Q ordinary atEleven : K)
  let y₀ := (ordinate P Q ordinary atEleven : K)
  let A := C (a : K) + C (b : K) * X
  obtain ⟨U, U0, Ueq, E⟩ := anchor_trace_with_opposite P Q ordinary atEleven a b c N (f : F)
  have yn : y₀ ≠ 0 := ordinate_nonzero P Q ordinary atEleven
  have neg_ps : ps (-U) = -ps U := map_neg (HahnSeries.ofPowerSeries ℤ K) U
  have opp : (ps (-U))^2 = finite x₀ (pRat (MixedAbelSpecialization.modelPolynomial K)) := by
    rw [neg_ps, neg_sq]
    exact Ueq
  have opp0 : (-U).constantCoeff = -y₀ := by rw [map_neg, U0]
  have zero : sheetResidue (abscissa P Q ordinary atEleven : K) (-ps U) a b c N (f : F) = 0 := by
    simpa only [sheetResidue, neg_ps] using
      logApprox_opposite_sheet_residue_zero h z m n f rel x₀ (-U) opp yn opp0
        (fibre_ordinates P Q ordinary atEleven (y := y) z hx) c N A
  rw [zero, add_zero] at E
  exact E

#print axioms anchor_trace

end
end MagicSquareCenter.MixedAbelAnchorFibres
