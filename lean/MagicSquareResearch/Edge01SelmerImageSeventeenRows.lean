import MagicSquareResearch.Edge01SelmerImageSeventeen

/-! Exact 17-adic reduction of the quintic and the published FullTwo basis. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImageSeventeen

open Polynomial Edge01Abel Edge01SelmerRank
open Edge01SelmerImageReal (fullTwo_real_exists)
open MagicSquareCenter.MixedDyadicDivisors (squareClass class_remove_square)
noncomputable section

/-- Only the two irreducible quadratic factors collide modulo 17. -/
theorem reduced_model : monicModel (ZMod 17)=X*(X^2-C (10:ZMod 17))^2 := by
  have A : (462:ZMod 17)^2*105=10 := by decide +kernel
  have B : (240:ZMod 17)^2*385=10 := by decide +kernel
  unfold monicModel
  rw [A,B,pow_two]
  ring

theorem repeated_factor_nonsquare : ∀ t : ZMod 17, t^2≠(10:ZMod 17) := by
  decide +kernel

private abbrev fullBasis := fullTwoDecl% localBasis
private abbrev fullReduce := fullTwoDecl% reduce
private abbrev fullPivot := fullTwoDecl% pivot

/-- The basis at 17 in the actual finite matrix. -/
theorem fullTwo_basis_17 : fullBasis 17=[30,40] := by decide +kernel

private theorem eq_of_xor_zero {t k : ℕ} (H : t ^^^ k=0) : t=k := by
  simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using
    congrArg (fun j => j ^^^ k) H

/-- Exact kernel of the 17-adic row reducer on packed codes. -/
theorem fullTwo_reduce_17 (t : ℕ) :
    fullReduce (fullBasis 17) t=0 ↔ t=0 ∨ t=30 ∨ t=40 ∨ t=54 := by
  rw [fullTwo_basis_17]
  constructor
  · intro H
    let s := if t.testBit (fullPivot 30) then t ^^^ 30 else t
    change (if s.testBit (fullPivot 40) then s ^^^ 40 else s)=0 at H
    have Hs : s=0 ∨ s=40 := by
      split_ifs at H
      · exact Or.inr (eq_of_xor_zero H)
      · exact Or.inl H
    unfold s at Hs
    split_ifs at Hs
    · rcases Hs with zero|forty
      · exact Or.inr (Or.inl (eq_of_xor_zero zero))
      · have P : (t ^^^ 30) ^^^ 40=0 := by rw [forty,Nat.xor_self]
        rw [Nat.xor_assoc,show (30:ℕ) ^^^ 40=54 by decide] at P
        exact Or.inr (Or.inr (Or.inr (eq_of_xor_zero P)))
    · rcases Hs with zero|forty
      · exact Or.inl zero
      · exact Or.inr (Or.inr (Or.inl forty))
  · rintro (rfl|rfl|rfl|rfl) <;> decide +kernel

/-- Every rational component has a representative that is a 17-adic unit.
The change of representative uses a rational square. -/
theorem first_unit_representative (G : DivisorClass) :
    ∃ (q : ℚ) (qn : q≠0),
      Additive.ofMul (squareClass q qn)=(etaleEvaluation G).1 ∧ padicValRat 17 q=0 := by
  let _ : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨q,_,_,qn,_,_,hq,_,_,_⟩ := fullTwo_real_exists G
  obtain ⟨k,hk⟩ := etaleEvaluation_first_even G qn hq
  let s : ℚ := (17:ℚ)^(-k)
  have sn : s≠0 := zpow_ne_zero _ (by norm_num)
  let t := q*s^2
  have tn : t≠0 := mul_ne_zero qn (pow_ne_zero 2 sn)
  refine ⟨t,tn,?_,?_⟩
  · exact (congrArg Additive.ofMul (class_remove_square qn sn tn rfl)).trans hq
  · change padicValRat 17 (q*s^2)=0
    rw [padicValRat.mul qn (pow_ne_zero 2 sn),padicValRat.pow,hk]
    change k+k+(2:ℤ)*padicValRat 17 ((17:ℚ)^(-k))=0
    rw [padicValRat.zpow,show padicValRat 17 (17:ℚ)=1 from padicValRat.self (by decide : 1<17)]
    ring

#print axioms first_unit_representative
#print axioms reduced_model
#print axioms repeated_factor_nonsquare
#print axioms fullTwo_basis_17
#print axioms fullTwo_reduce_17
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImageSeventeen

