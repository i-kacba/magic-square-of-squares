import MagicSquareResearch.MixedAbelActualExpansionsRelation
import MagicSquareResearch.MixedAbelGlobalDiskFinite
import MagicSquareResearch.MixedAbelGlobalDiskFunction
import MagicSquareResearch.MixedAbelGlobalDiskLog

/-! Compare a centered anchor log with the signed sheet at its actual point. -/
namespace MagicSquareCenter.MixedAbelAnchorFibres

open Polynomial MixedAbelDiskDivisor MixedAbelPolar MixedAbelGlobalResidue
open MixedAbelGlobalDisk MixedAbelActualExpansions MixedAbelRelation
open MixedAbelTraceSupport (logApprox)
open MixedAbelSpecialization (modelPolynomial)
open MixedAbelKernel
open MixedCantorGeometry (Affine)
open MixedCantorLog (LocalPair seed eleven)
open scoped PowerSeries LaurentSeries

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "Q₇" => ℚ_[7]
local notation "F" => FractionRing Affine
local notation "S" => Q₇⟦X⟧
local notation "T" => (PowerSeries.X : S)
local instance : Algebra ℚ FunctionField :=
  (MixedAbelIdenticalFraction.ofScalar.comp (Rat.castHom Q₇)).toAlgebra

def logResidue (r : F →+* FunctionField) (q : O) (hq : ‖q‖ < 1)
    (a : O⟦X⟧) (c : Q₇ˣ) (N : ℕ) (f : F) : Q₇ :=
  (localExpansion q hq (aeval (normalize c (r f) - 1) (MixedAbelBoundary.logPartial N) *
    frac (includeSeries a))).coeff (-1)

def sheetResidue (x : Q₇) (U : Q₇⸨X⸩) (a b : O) (c : Q₇ˣ) (N : ℕ) (f : F) : Q₇ :=
  let L := logApprox f c N
  residue (sheet (finite x L.re) (finite x L.im)
    (finite x (pRat (C (a : Q₇) + C (b : Q₇) * X))) U)

theorem pRat_linear (a b : Q₇) :
    pRat (C a + C b * X) = RatFunc.C a + RatFunc.C b * RatFunc.X := by
  simp only [pRat, map_add, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]

/-- At a center with nonzero ordinate, the local coordinate and the global
signed sheet give the same coefficient of the logarithmic differential. -/
theorem finite_sheet (A : FiniteChart) (param : HasParameter A) (q : O) (hq : ‖q‖ < 1)
    (a b : O) (W : O⟦X⟧) (c : Q₇ˣ) (N : ℕ) (f : F) (x₀ y₀ : Q₇)
    (yn : y₀ ≠ 0)
    (hx : (shifted (K := Q₇) q hq A.x).constantCoeff = x₀)
    (hy : (shifted (K := Q₇) q hq A.y).constantCoeff = y₀)
    (u : Sˣ) (hu : shifted (K := Q₇) q hq A.x = PowerSeries.C x₀ + T * (u : S))
    (hw : let e := shifted (K := Q₇) q hq
      e W * (2 * e A.y) =
        (PowerSeries.C (a : Q₇) + PowerSeries.C (b : Q₇) * e A.x) *
        PowerSeries.derivative Q₇ (e A.x)) :
    ∃ U : S, U.constantCoeff = y₀ ∧ (ps U)^2 = finite x₀ (pRat (modelPolynomial Q₇)) ∧
      logResidue (restrictFunction A param) q hq W c N f =
        sheetResidue x₀ (ps U) a b c N f := by
  let k := shifted (K := Q₇) q hq
  let x := k A.x
  let y := k A.y
  let w := k W
  let G := modelPolynomial Q₇
  have eq : y^2 = aeval x G := by
    have H := congrArg k A.equation
    simpa only [k, x, y, G, map_pow, shifted_aeval, mapped_g_model] using H
  have point : y₀^2 = G.eval x₀ := by
    have E := congrArg PowerSeries.constantCoeff eq
    simpa only [map_pow, constant_aeval, x, y, k, hx, hy] using E
  obtain ⟨U, U0, Ueq⟩ := exists_chart_at_ordinate G yn point
  let L₀ := logApprox f c N
  let s := T * (u : S)
  let L := laurentSubst s (by simp [s]) (unit_parameter_linear u)
  let e := L.comp (finite x₀)
  obtain ⟨Xeq, Yeq, R⟩ :=
    unramified_disk_residue G x₀ y₀ (a : Q₇) (b : Q₇) x y w U yn hy U0 eq Ueq u hu hw
      L₀.re L₀.im
  change e RatFunc.X = ps x at Xeq
  change L (ps U) = ps y at Yeq
  have E : (ps y)^2 = e (pRat G) := by
    change _ = L (finite x₀ (pRat G))
    rw [←Ueq, map_pow, Yeq]
  let r := restrictFunction A param
  have XY := finite_expansion_xy A param q hq
  have D := localExpansion_logApprox e (ps y) E r q hq (XY.1.trans Xeq.symm)
    (XY.2 : _) f c N
  have Wexp : localExpansion q hq (frac (includeSeries W)) = ps w := by
    simpa only [w, k, extendLaurent_self] using localExpansion_integral (K := Q₇) q hq W
  refine ⟨U, U0, Ueq, ?_⟩
  have De : e L₀.re + e L₀.im * ps y = localExpansion q hq
      (aeval (normalize c (r f) - 1) (MixedAbelBoundary.logPartial N)) := D
  change residue ((e L₀.re + e L₀.im * ps y) * ps w) = _ at R
  rw [De, ←Wexp, ←map_mul] at R
  simpa only [logResidue, sheetResidue, pRat_linear, residue_apply] using R

#print axioms finite_sheet

end
end MagicSquareCenter.MixedAbelAnchorFibres
