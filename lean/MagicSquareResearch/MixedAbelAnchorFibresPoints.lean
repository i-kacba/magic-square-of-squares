import MagicSquareResearch.MixedAbelAnchorFibres
import MagicSquareResearch.MixedAbelAnchorFibresCoordinates

/-! The two finite anchor charts, each at the seed and eleven endpoint. -/
namespace MagicSquareCenter.MixedAbelAnchorFibres

open Polynomial MixedAbelDiskDivisor MixedAbelGlobalResidue MixedAbelGlobalDisk
open MixedAbelActualExpansions MixedAbelRelation MixedAbelKernel
open MixedAbelSpecialization (modelPolynomial)
open MixedAbelTraceSupport (logApprox)
open MixedCantorLog (LocalPair seed eleven residue49)
open MixedCantorGeometry (Affine)
open MixedChabautyDisk (evaluate)
open scoped PowerSeries LaurentSeries

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "Q₇" => ℚ_[7]
local notation "F" => FractionRing Affine
local notation "S" => Q₇⟦X⟧
local notation "T" => (PowerSeries.X : S)
variable (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)


private theorem shift_combination (q : O) (hq : ‖q‖ < 1)
    (a b : O) (V₀ V₁ : O⟦X⟧) (x y : S)
    (h₀ : shifted (K := Q₇) q hq V₀ * (2 * y) = x^0 * PowerSeries.derivative Q₇ x)
    (h₁ : shifted (K := Q₇) q hq V₁ * (2 * y) = x^1 * PowerSeries.derivative Q₇ x) :
    shifted (K := Q₇) q hq (combination a b V₀ V₁) * (2 * y) =
      (PowerSeries.C (a : Q₇) + PowerSeries.C (b : Q₇) * x) * PowerSeries.derivative Q₇ x := by
  simp only [combination, map_add, map_mul, shifted_C]
  change ((PowerSeries.C (a : Q₇) * _ + PowerSeries.C (b : Q₇) * _) * (2 * y)) = _
  simp only [pow_zero, one_mul] at h₀
  simp only [pow_one] at h₁
  linear_combination PowerSeries.C (a : Q₇) * h₀ + PowerSeries.C (b : Q₇) * h₁

set_option maxHeartbeats 1000000 in
/-- All four endpoint contributions, using the sheet whose constant term
is the actual ordinate over the seven-adics. -/
theorem anchor_sheet (ordinary atEleven : Bool) (a b : O) (c : Q₇ˣ) (N : ℕ) (f : F) :
    let q := displacement P Q ordinary atEleven
    let x := (abscissa P Q ordinary atEleven : Q₇)
    let y := (ordinate P Q ordinary atEleven : Q₇)
    ∃ U : S, U.constantCoeff = y ∧ (ps U)^2 = finite x (pRat (modelPolynomial Q₇)) ∧
      logResidue (anchorFunction P ordinary) q (displacement_small P Q ordinary atEleven)
        (anchorForm P a b ordinary) c N f = sheetResidue x (ps U) a b c N f := by
  let D := seedCenter P
  let R := endpoint P Q atEleven
  let A := seriesAt D
  have E := endpoint_eval A (displacement_small P Q true atEleven)
    (displacement_small P Q false atEleven) (offset_ord P Q atEleven) (offset_branch P Q atEleven)
  cases ordinary with
  | true =>
    let q := displacement P Q true atEleven
    let hq := displacement_small P Q true atEleven
    let e := shifted (K := Q₇) q hq
    have chart_x : e (ordinaryChart A).x =
        PowerSeries.C (integralMap (K := Q₇) (D.xOrd + q)) + T :=
      shifted_parameter q hq D.xOrd
    have x_eq : e (ordinaryChart A).x = PowerSeries.C (R.xOrd : Q₇) + T := by
      have hq_eq : D.xOrd + q = R.xOrd := offset_ord P Q atEleven
      rw [chart_x, hq_eq] <;> rfl
    obtain ⟨y0, _, L₀⟩ := shifted_ordinary (K := Q₇) A q hq 0
    have L₁ := (shifted_ordinary (K := Q₇) A q hq 1).2.2
    have hx : (e (ordinaryChart A).x).constantCoeff = (R.xOrd : Q₇) := by simp [x_eq]
    have hy : (e (ordinaryChart A).y).constantCoeff = (R.yOrd : Q₇) := by
      change (e A.yOrd).constantCoeff = _
      rw [y0, E.1] <;> rfl
    have W := shift_combination q hq a b (ordForm A 0) (ordForm A 1) _ _ L₀ L₁
    rw [←chart_x] at W
    exact finite_sheet (ordinaryChart A) (anchor_has_parameter P true) q hq a b
      (OrdinaryForm P a b) c N f (R.xOrd : Q₇) (R.yOrd : Q₇)
      (ordinate_nonzero P Q true atEleven) hx hy
      1 (by
        change e (ordinaryChart A).x = PowerSeries.C (R.xOrd : Q₇) + T * (↑(1 : Sˣ) : S)
        simpa only [Units.val_one, mul_one] using x_eq)
      W
  | false =>
    let q := displacement P Q false atEleven
    let hq := displacement_small P Q false atEleven
    let e := shifted (K := Q₇) q hq
    have chart_y : e (branchChart A).y =
        PowerSeries.C (integralMap (K := Q₇) (D.yBranch + q)) + T :=
      shifted_parameter q hq D.yBranch
    have y_eq : e (branchChart A).y = PowerSeries.C (R.yBranch : Q₇) + T := by
      have hq_eq : D.yBranch + q = R.yBranch := offset_branch P Q atEleven
      rw [chart_y, hq_eq] <;> rfl
    obtain ⟨x0, eq, L₀⟩ := shifted_branch (K := Q₇) A q hq 0
    have L₁ := (shifted_branch (K := Q₇) A q hq 1).2.2
    have hx : (e (branchChart A).x).constantCoeff = (R.xBranch : Q₇) := by
      change (e A.xBranch).constantCoeff = _
      rw [x0, E.2] <;> rfl
    have hy : (e (branchChart A).y).constantCoeff = (R.yBranch : Q₇) := by simp [y_eq]
    have Eq : (PowerSeries.C (R.yBranch : Q₇) + T)^2 =
        aeval (e (branchChart A).x) (MixedAbelKernel.g.map (integralMap (K := Q₇))) := by
      have Y' : PowerSeries.C (integralMap (K := Q₇) (D.yBranch + q)) + T =
          PowerSeries.C (R.yBranch : Q₇) + T := by rw [offset_branch P Q atEleven] <;> rfl
      rw [←Y']
      exact eq
    have yn : (R.yBranch : Q₇) ≠ 0 := ordinate_nonzero P Q false atEleven
    obtain ⟨_, _, u, H⟩ := nonzero_ordinate_parameter _ hx yn Eq
    have x_eq : e (branchChart A).x = PowerSeries.C (R.xBranch : Q₇) + T * (u : S) := by
      exact (sub_eq_iff_eq_add.mp H).trans (add_comm _ _)
    have W := shift_combination q hq a b (branchForm A 0) (branchForm A 1) _ _ L₀ L₁
    rw [←chart_y] at W
    exact finite_sheet (branchChart A) (anchor_has_parameter P false) q hq a b
      (RamifiedForm P a b) c N f (R.xBranch : Q₇) (R.yBranch : Q₇) yn hx hy u x_eq W

/-- The trace splits into the actual anchor contribution and the
contribution of the opposite ordinate. -/
theorem anchor_trace_with_opposite
    (ordinary atEleven : Bool) (a b : O) (c : Q₇ˣ) (N : ℕ) (f : F) :
    let q := displacement P Q ordinary atEleven
    let x := (abscissa P Q ordinary atEleven : Q₇)
    let y := (ordinate P Q ordinary atEleven : Q₇)
    ∃ U : S, U.constantCoeff = y ∧ (ps U)^2 = finite x (pRat (modelPolynomial Q₇)) ∧
      logResidue (anchorFunction P ordinary) q (displacement_small P Q ordinary atEleven)
        (anchorForm P a b ordinary) c N f + sheetResidue x (-ps U) a b c N f =
      resFinite x ((logApprox f c N).im * pRat (C (a : Q₇) + C (b : Q₇) * X)) := by
  obtain ⟨U, U0, Ueq, E⟩ := anchor_sheet P Q ordinary atEleven a b c N f
  have Un : ps U ≠ 0 := by
    intro Z
    exact ordinate_nonzero P Q ordinary atEleven
      (U0.symm.trans ((ps_coeff_zero U).symm.trans (by rw [Z, HahnSeries.coeff_zero])))
  refine ⟨U, U0, Ueq, ?_⟩
  rw [E]
  exact unramified_finite_trace _ _ _ _ Un

#print axioms anchor_sheet
#print axioms anchor_trace_with_opposite

end
end MagicSquareCenter.MixedAbelAnchorFibres
