import MagicSquareResearch.MixedQuarticOrderClass
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-! Rank and independent named unit classes for the quartic descent. -/
namespace MixedQuarticOrder

open NumberField
open scoped NumberField

noncomputable section

theorem unit_rank : NumberField.Units.rank K=2 := by
  rw [NumberField.Units.rank, NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    real_places,complex_places]

private def reduction7 : O →+* ZMod 7 := smallReduction 0
private def reduction11 : O →+* ZMod 11 := smallReduction 1
private def reduction13 : O →+* ZMod 13 := smallReduction 2

private theorem theta_residue7 : reduction7 thetaInt=2 :=
  (show ∀ x:ZMod 7, quartic x=0 → x=2 by decide) _ (root_of_reduction reduction7)

private theorem theta_residue11 : reduction11 thetaInt=8 :=
  (show ∀ x:ZMod 11, quartic x=0 → x=8 by decide) _ (root_of_reduction reduction11)

private theorem theta_residue13 : reduction13 thetaInt=9 :=
  (show ∀ x:ZMod 13, quartic x=0 → x=9 by decide) _ (root_of_reduction reduction13)

private theorem eta_residue7 : reduction7 eta=1 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have E := scaled_residue reduction7 ![4,0,-1,0]
  change 64*reduction7 eta = _ at E
  rw [theta_residue7] at E
  exact mul_left_cancel₀ (by decide : (64:ZMod 7)≠0)
    (E.trans (by decide : residueEval ![4,0,-1,0] (2:ZMod 7)=64*1))

private theorem eta_residue11 : reduction11 eta=6 := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have E := scaled_residue reduction11 ![4,0,-1,0]
  change 64*reduction11 eta = _ at E
  rw [theta_residue11] at E
  exact mul_left_cancel₀ (by decide : (64:ZMod 11)≠0)
    (E.trans (by decide : residueEval ![4,0,-1,0] (8:ZMod 11)=64*6))

private theorem eta_residue13 : reduction13 eta=8 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  have E := scaled_residue reduction13 ![4,0,-1,0]
  change 64*reduction13 eta = _ at E
  rw [theta_residue13] at E
  exact mul_left_cancel₀ (by decide : (64:ZMod 13)≠0)
    (E.trans (by decide : residueEval ![4,0,-1,0] (9:ZMod 13)=64*8))

private theorem mask_test :
    ∀ a b c : Fin 2,
      (∃ x : ZMod 7, (-1)^a.val*2^b.val*1^c.val=x^2) →
      (∃ x : ZMod 11, (-1)^a.val*8^b.val*6^c.val=x^2) →
      (∃ x : ZMod 13, (-1)^a.val*9^b.val*8^c.val=x^2) → a.val=0∧b.val=0∧c.val=0 := by
  decide

/-- The classes of `-1`, theta, and eta are independent modulo squares.
The three residue reductions distinguish the eight masks. -/
theorem named_unit_mask_square {a b c : Fin 2} {x : O}
    (H : (-1:O)^a.val*thetaInt^b.val*eta^c.val=x^2) :
    a.val=0∧b.val=0∧c.val=0 := by
  apply mask_test a b c
  · exact ⟨reduction7 x,by
      simpa only [map_mul,map_pow,map_neg,map_one,theta_residue7,eta_residue7] using congrArg reduction7 H⟩
  · exact ⟨reduction11 x,by
      simpa only [map_mul,map_pow,map_neg,map_one,theta_residue11,eta_residue11] using congrArg reduction11 H⟩
  · exact ⟨reduction13 x,by
      simpa only [map_mul,map_pow,map_neg,map_one,theta_residue13,eta_residue13] using congrArg reduction13 H⟩

#print axioms unit_rank
#print axioms named_unit_mask_square
end
end MixedQuarticOrder
