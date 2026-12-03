import MagicSquareResearch.MixedAbelActualExpansionsRelation
import MagicSquareResearch.MixedAbelGlobalDiskShift

/-! The two finite anchor charts, each at the seed and eleven endpoint. -/
namespace MagicSquareCenter.MixedAbelAnchorFibres

open Polynomial MixedAbelDiskDivisor MixedAbelGlobalDisk
open MixedAbelActualExpansions MixedAbelRelation MixedAbelKernel
open MixedAbelSpecialization (modelPolynomial)
open MixedCantorLog (LocalPair seed eleven residue7 residue49 poly model residue_eq_zero_iff_small)
open MixedCantorGeometry (Affine)
open MixedChabautyDisk (evaluate)
open scoped PowerSeries LaurentSeries

noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FractionRing Affine
local notation "S" => K⟦X⟧
local notation "T" => (PowerSeries.X : S)
variable (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)

def endpoint (atEleven : Bool) : DiskPair :=
  if atEleven then elevenCenter Q else seedCenter P

def abscissa (ordinary atEleven : Bool) : O :=
  if ordinary then (endpoint P Q atEleven).xOrd else (endpoint P Q atEleven).xBranch

def ordinate (ordinary atEleven : Bool) : O :=
  if ordinary then (endpoint P Q atEleven).yOrd else (endpoint P Q atEleven).yBranch

def displacement (ordinary atEleven : Bool) : O :=
  if atEleven then anchorParameter P Q ordinary else 0

def anchorForm (a b : O) (ordinary : Bool) : O⟦X⟧ :=
  if ordinary then OrdinaryForm P a b else RamifiedForm P a b

theorem displacement_small (ordinary atEleven : Bool) : ‖displacement P Q ordinary atEleven‖ < 1 := by
  cases atEleven with
  | false => simp [displacement]
  | true =>
    rw [displacement, if_pos rfl, PadicInt.norm_def]
    apply lt_of_le_of_lt _ (show (1 : ℝ) / 7 < 1 by norm_num)
    cases ordinary
    · exact (parameter_bounds P Q).2
    · exact (parameter_bounds P Q).1

theorem ordinate_nonzero (ordinary atEleven : Bool) : (ordinate P Q ordinary atEleven : K) ≠ 0 := by
  intro Z
  have Z' : ordinate P Q ordinary atEleven = 0 := Subtype.ext Z
  have E := congrArg residue49 Z'
  rw [map_zero] at E
  cases atEleven <;> cases ordinary
  · change residue49 (P.d * P.xBranch + P.c) = 0 at E
    rw [P.yBranch_residue] at E
    exact (by decide : (14 : ZMod 49) ≠ 0) E
  · change residue49 (P.d * P.xOrd + P.c) = 0 at E
    rw [P.yOrd_residue] at E
    exact (by decide : (16 : ZMod 49) ≠ 0) E
  · change residue49 (Q.d * Q.xBranch + Q.c) = 0 at E
    rw [Q.yBranch_residue] at E
    exact (by decide : (7 : ZMod 49) ≠ 0) E
  · change residue49 (Q.d * Q.xOrd + Q.c) = 0 at E
    rw [Q.yOrd_residue] at E
    exact (by decide : (44 : ZMod 49) ≠ 0) E

theorem offset_ord (atEleven : Bool) :
    (seedCenter P).xOrd + displacement P Q true atEleven = (endpoint P Q atEleven).xOrd := by
  cases atEleven
  · simp [displacement, endpoint]
  · change P.xOrd + (Q.xOrd - P.xOrd) = Q.xOrd
    ring

theorem offset_branch (atEleven : Bool) :
    (seedCenter P).yBranch + displacement P Q false atEleven = (endpoint P Q atEleven).yBranch := by
  cases atEleven
  · simp [displacement, endpoint]
  · change P.d * P.xBranch + P.c + ((Q.d * Q.xBranch + Q.c) - (P.d * P.xBranch + P.c)) =
      Q.d * Q.xBranch + Q.c
    ring

theorem endpoint_eval {D R : DiskPair} (A : SeriesAt D) {o b : O}
    (ho : ‖o‖ < 1) (hb : ‖b‖ < 1) (eo : D.xOrd + o = R.xOrd) (eb : D.yBranch + b = R.yBranch) :
    evaluate o ho A.yOrd = R.yOrd ∧ evaluate b hb A.xBranch = R.xBranch := by
  obtain ⟨r, hr⟩ := (pointAt_bijective A).surjective R
  have ox := congrArg DiskPair.xOrd hr
  have by' := congrArg DiskPair.yBranch hr
  change D.xOrd + 7 * r.1 = R.xOrd at ox
  change D.yBranch + 7 * r.2 = R.yBranch at by'
  have eo' : o = 7 * r.1 := add_left_cancel (eo.trans ox.symm)
  have eb' : b = 7 * r.2 := add_left_cancel (eb.trans by'.symm)
  subst o
  subst b
  exact ⟨congrArg DiskPair.yOrd hr, congrArg DiskPair.xBranch hr⟩

theorem abscissa_mod (ordinary atEleven : Bool) :
    residue7 (abscissa P Q ordinary atEleven) = if ordinary then 4 else 2 := by
  cases ordinary
  · exact (endpoint P Q atEleven).xBranch_mod
  · exact (endpoint P Q atEleven).xOrd_mod

private theorem abscissae_distinct (ordinary : Bool) :
    abscissa P Q ordinary false ≠ abscissa P Q ordinary true := by
  intro E
  cases ordinary with
  | true =>
    change P.xOrd = Q.xOrd at E
    have H := congrArg residue49 E
    rw [P.xOrd_residue, Q.xOrd_residue] at H
    exact (by decide : (32 : ZMod 49) ≠ 39) H
  | false =>
    change P.xBranch = Q.xBranch at E
    have H : (P.d * P.xBranch + P.c)^2 = (Q.d * Q.xBranch + Q.c)^2 := by
      rw [P.onCurveBranch, Q.onCurveBranch, E]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp H with H | H
    · have R := congrArg residue49 H
      rw [P.yBranch_residue, Q.yBranch_residue] at R
      exact (by decide : (14 : ZMod 49) ≠ 7) R
    · have R := congrArg residue49 H
      rw [map_neg, P.yBranch_residue, Q.yBranch_residue] at R
      exact (by decide : (14 : ZMod 49) ≠ -7) R

theorem abscissa_indices {o e o' e' : Bool}
    (H : (abscissa P Q o e : K) = (abscissa P Q o' e' : K)) :
    o = o' ∧ e = e' := by
  have E : abscissa P Q o e = abscissa P Q o' e' := Subtype.ext H
  have I : o = o' := by
    have R := congrArg residue7 E
    rw [abscissa_mod, abscissa_mod] at R
    cases o <;> cases o' <;> first | rfl |
      exact False.elim ((by decide : (2 : ZMod 7) ≠ 4) R) |
      exact False.elim ((by decide : (4 : ZMod 7) ≠ 2) R)
  subst o'
  have J : e = e' := by
    cases e <;> cases e' <;> first | rfl |
      exact False.elim (abscissae_distinct P Q o E) |
      exact False.elim (abscissae_distinct P Q o E.symm)
  exact ⟨rfl, J⟩

private theorem same_ordinate {o e o' e' : Bool}
    (H : (abscissa P Q o e : K) = (abscissa P Q o' e' : K)) :
    ordinate P Q o e = ordinate P Q o' e' := by
  obtain ⟨rfl, rfl⟩ := abscissa_indices P Q H
  rfl

private theorem local_chart_roots {A : MixedCantorLog.Chart} {x₄ y₄ x₂ y₂ : ZMod 49}
    (R : LocalPair A x₄ y₄ x₂ y₂)
    (xo : (ZMod.cast x₄ : ZMod 7) = 4) (yo : (ZMod.cast y₄ : ZMod 7) = 2)
    (xb : (ZMod.cast x₂ : ZMod 7) = 2) (yb : (ZMod.cast y₂ : ZMod 7) = 0)
    {x : K} (root : (A.u.map (Rat.castHom K)).eval x = 0) :
    x = (R.xOrd : K) ∨ x = (R.xBranch : K) := by
  obtain ⟨Aeq, Beq, _, _⟩ := local_coefficients R xo yo xb yb
  change R.xOrd * R.xBranch = R.a at Aeq
  change -(R.xOrd + R.xBranch) = R.b at Beq
  have A' : (R.xOrd : K) * (R.xBranch : K) = (R.a : K) := by
    simpa only [PadicInt.coe_mul] using congrArg (fun u : O => (u : K)) Aeq
  have B' : -((R.xOrd : K) + (R.xBranch : K)) = (R.b : K) := by
    simpa only [PadicInt.coe_neg, PadicInt.coe_add] using congrArg (fun u : O => (u : K)) Beq
  have ev : (A.u.map (Rat.castHom K)).eval x =
      (x - (R.xOrd : K)) * (x - (R.xBranch : K)) := by
    rw [R.u_chart]
    simp only [poly, eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero]
    rw [←A', ←B']
    ring
  simpa only [ev, mul_eq_zero, sub_eq_zero] using root

private theorem local_chart_ordinate {A : MixedCantorLog.Chart} {x₄ y₄ x₂ y₂ : ZMod 49}
    (R : LocalPair A x₄ y₄ x₂ y₂) (x : O) :
    (A.v.map (Rat.castHom K)).eval (x : K) = ((R.d * x + R.c : O) : K) := by
  rw [R.v_chart]
  simp only [poly, eval_add, eval_mul, eval_C, eval_X, mul_zero, add_zero,
    PadicInt.coe_add, PadicInt.coe_mul]
  ring

theorem rational_abscissa_ne {x : ℚ} (z : Bool) (hx : inDisk z x)
    {r : O} (hr : residue7 r ≠ 0) : (x : K) ≠ (r : K) := by
  intro E
  have r1 : ‖(r : K)‖ = 1 := by
    rw [←PadicInt.norm_def]
    exact le_antisymm (PadicInt.norm_le_one _) (le_of_not_gt
      (fun h => hr ((residue_eq_zero_iff_small r).mpr h)))
  have normx : ‖(x : K)‖ = 1 := by rw [E, r1]
  have norm_num_den : ‖(x.num : K)‖ = ‖(x.den : K)‖ := by
    rw [←x.num_div_den] at normx
    push_cast at normx
    rw [norm_div] at normx
    exact (div_eq_one_iff_eq (norm_ne_zero_iff.mpr (by exact_mod_cast x.den_nz))).mp normx
  have divBoth : 7 ∣ x.num.natAbs ↔ 7 ∣ x.den := by
    rw [←Int.natCast_dvd (m := 7), ←Padic.norm_intCast_lt_one_iff (p := 7),
      ←Padic.norm_natCast_lt_one_iff (p := 7), norm_num_den]
  have HD : 7 ∣ x.num.natAbs ∧ 7 ∣ x.den := by
    cases z
    · exact ⟨divBoth.mpr hx, hx⟩
    · exact ⟨hx, divBoth.mp hx⟩
  have D := Nat.dvd_gcd HD.1 HD.2
  rw [x.reduced.gcd_eq_one] at D
  exact (by decide : ¬7 ∣ 1) D

/-- All charts meeting an anchor fibre have the labelled ordinate. The
target point is on a different residue disk, and the zero fibre is disjoint. -/
theorem fibre_ordinates (ordinary atEleven : Bool) {x y : ℚ} (z : Bool) (hx : inDisk z x) :
    ∀ A ∈ [eleven, seed, pointChart x y, MixedCantorLog.branch],
      (A.u.map (Rat.castHom K)).eval (abscissa P Q ordinary atEleven : K) = 0 →
      (A.v.map (Rat.castHom K)).eval (abscissa P Q ordinary atEleven : K) =
        (ordinate P Q ordinary atEleven : K) := by
  let r := abscissa P Q ordinary atEleven
  have r0 : residue7 r ≠ 0 := by
    rw [show r = abscissa P Q ordinary atEleven from rfl, abscissa_mod]
    cases ordinary <;> decide
  intro A hA hroot
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl
  · rcases local_chart_roots Q (by decide) (by decide) (by decide) (by decide) hroot with E | E
    · rw [E, local_chart_ordinate]
      exact congrArg (fun u : O => (u : K)) (same_ordinate P Q (o' := true) (e' := true) E).symm
    · rw [E, local_chart_ordinate]
      exact congrArg (fun u : O => (u : K)) (same_ordinate P Q (o' := false) (e' := true) E).symm
  · rcases local_chart_roots P (by decide) (by decide) (by decide) (by decide) hroot with E | E
    · rw [E, local_chart_ordinate]
      exact congrArg (fun u : O => (u : K)) (same_ordinate P Q (o' := true) (e' := false) E).symm
    · rw [E, local_chart_ordinate]
      exact congrArg (fun u : O => (u : K)) (same_ordinate P Q (o' := false) (e' := false) E).symm
  · have E : (r : K) = (x : K) := by
      change (r : K) = (Rat.castHom K) x
      simpa only [pointChart, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        eval_sub, eval_X, eval_C, sub_eq_zero] using hroot
    exact False.elim (rational_abscissa_ne z hx r0 E.symm)
  · have E : (r : K) = 0 := by
      simpa only [MixedCantorLog.branch, Polynomial.map_X, eval_X] using hroot
    exact False.elim (r0 (by rw [show r = 0 from Subtype.ext E, map_zero]))

#print axioms displacement_small
#print axioms ordinate_nonzero
#print axioms abscissa_indices
#print axioms rational_abscissa_ne
#print axioms fibre_ordinates

end
end MagicSquareCenter.MixedAbelAnchorFibres
