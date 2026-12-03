import MagicSquareResearch.Edge01SelmerRankMap
import MagicSquareResearch.Edge01SelmerRankEndpoint

/-! The exact remaining descent and pairing hypotheses for the 24/25 edge. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerRank

open Edge01Abel
noncomputable section

/-- Only the reverse implication of the halving criterion is needed here.
The supplied coordinates must faithfully express the actual evaluated
classes in the radical of the audited five-coordinate pairing model. -/
theorem rank_of_etale_evaluation
    (fg : AddGroup.FG DivisorClass)
    (halving : ∀ a : DivisorClass, etaleEvaluation a=0 → ∃ b : DivisorClass, 2 • b=a)
    (coord : Set.range etaleEvaluation ↪ {x : SelmerCoordinates // inPairingRadical x}) :
    Module.rank ℤ DivisorClass≤1 := by
  let f (a : DivisorClass) : Set.range etaleEvaluation := ⟨etaleEvaluation a,⟨a,rfl⟩⟩
  let q : (DivisorClass ⧸ doubles DivisorClass) → Set.range etaleEvaluation :=
    Quotient.lift f (by
      intro a b eq
      obtain ⟨c,hc⟩ := QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.sound eq)
      apply Subtype.ext
      change etaleEvaluation a=etaleEvaluation b
      apply sub_eq_zero.mp
      rw [←map_sub etaleEvaluation a b,←hc]
      exact etaleEvaluation_double c)
  have inj : Function.Injective q := by
    intro x y he
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective y
    have H := congrArg (fun c : Set.range etaleEvaluation => c.val) he
    change etaleEvaluation a=etaleEvaluation b at H
    apply QuotientAddGroup.eq_iff_sub_mem.mpr
    apply halving
    rw [map_sub etaleEvaluation a b,H]
    exact sub_self (etaleEvaluation b)
  exact rank_le_one_from_radical_embedding fg ((⟨q,inj⟩ : _ ↪ _).trans coord)

theorem edge_collision_of_etale_evaluation
    (fg : AddGroup.FG DivisorClass)
    (halving : ∀ a : DivisorClass, etaleEvaluation a=0 → ∃ b : DivisorClass, 2 • b=a)
    (coord : Set.range etaleEvaluation ↪ {x : SelmerCoordinates // inPairingRadical x})
    {v : ℚ} (hl : -25<v) (hu : v<25) (hs : SmoothEdge.SixSquares v) : v^2=576 := by
  have rank := rank_of_etale_evaluation fg halving coord
  apply EdgeOtherJacobians.edge_collision_of_disk01 _ hl hu hs
  apply Edge01SquareDisk.disk_of_periods
  exact disk_periods_of_principal_abel rank exactAnchor43.ideal exactAnchor43.ordinary
    exactAnchor43.L₀ exactAnchor43.L₁ exactAnchor43.first_residue exactAnchor43.second_residue
    Fibre.Annular.principal_abel_exact43

#print axioms rank_of_etale_evaluation
#print axioms edge_collision_of_etale_evaluation

end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerRank
