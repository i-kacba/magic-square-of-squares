import MagicSquareResearch.MixedAbelAnchorFibresTrace
import MagicSquareResearch.MixedAbelCenteredCoefficientMap
import MagicSquareResearch.MixedAbelFibreSum

/-! The two endpoints of either anchor disk in the trace on the line. -/
namespace MagicSquareCenter.MixedAbelActualExpansions
open Polynomial MixedAbelAnchorFibres MixedAbelFibreSum MixedAbelGlobalResidue
open MixedAbelTraceSupport MixedCantorGeometry MixedCantorLog MixedAbelRelation MixedAbelDiskDivisor
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
local notation "F" => FractionRing Affine

private theorem centered_congr {f : FunctionField} {W : Series} {j : ℕ} {p q : O}
    (eq : p=q) (hp : ‖p‖<1) (hq : ‖q‖<1) :
    centeredResidue f W j p hp = centeredResidue f W j q hq := by subst q; rfl

theorem anchor_residue_sum (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    (ordinary : Bool) (a b : O) {x y : ℚ} (h : y^2=x*MixedPairHalf.D x) (z : Bool) (hx : inDisk z x)
    (m n : ℤ) (f : Fˣ) (rel : anchor^n*toPrincipalIdeal Affine F f=(diskDivisor h z)^m)
    (c : Kˣ) (E : ActualExpansion (normalize c (anchorFunction P ordinary f)) (anchorForm P a b ordinary)
      (-n) ((anchorParameter P Q ordinary : O):K)) (j : ℕ) :
    let tr := (logApprox (f:F) c j).im * pRat (C (a:K)+C (b:K)*X)
    E.expansion.residue j =
      resFinite (abscissa P Q ordinary true : K) tr + resFinite (abscissa P Q ordinary false : K) tr := by
  intro tr
  have ne : ((anchorParameter P Q ordinary : O):K)≠0 := by
    cases ordinary
    · exact (anchor_parameters_ne P Q).2
    · exact (anchor_parameters_ne P Q).1
  have actual (p : O) (hp : ‖p‖<1) :
      centeredResidue (normalize c (anchorFunction P ordinary f)) (anchorForm P a b ordinary) j p hp =
      logResidue (anchorFunction P ordinary) p hp (anchorForm P a b ordinary) c j f :=
    centeredResidue_eval₂ _ _ _ _ _ (MixedAbelIdenticalFraction.ofScalar.comp (Rat.castHom K))
  have first := anchor_trace P Q ordinary false a b c j h z hx m n f rel
  have last := anchor_trace P Q ordinary true a b c j h z hx m n f rel
  have e : E.integralParameter=anchorParameter P Q ordinary := Subtype.ext E.parameter_eq
  rw [E.residue_at_endpoints j ne,add_comm]
  apply congrArg₂ (·+·)
  · have hs := displacement_small P Q ordinary true
    exact (centered_congr e (E.surrounds.trans E.radius_lt_one) hs).trans ((actual _ hs).trans last)
  · exact (actual 0 (by simp)).trans first

#print axioms anchor_residue_sum
end
end MagicSquareCenter.MixedAbelActualExpansions
