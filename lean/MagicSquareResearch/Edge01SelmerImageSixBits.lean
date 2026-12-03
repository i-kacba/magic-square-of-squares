import MagicSquareResearch.Edge01SelmerImageRational
import MagicSquareResearch.Edge01SelmerImageSeventeenRows

/-! Six rational bits suffice on the actual divisor-class image. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImageRational

open Edge01Abel Edge01SelmerRank
noncomputable section

theorem last_coordinate_zero (G : DivisorClass) :
    coordinates (etaleEvaluation G).1.toMul (Fin.last 6) = 0 := by
  obtain ⟨q, qn, hq, hv⟩ := Edge01SelmerImageSeventeen.first_unit_representative G
  rw [coordinates_of_representative G q qn hq]
  change ((padicValRat 17 q : ℤ) : ZMod 2) = 0
  simp [hv]

private theorem reconstruct (G : DivisorClass) :
    decode (Fin.lastCases 0 (fun i : Fin 6 =>
      coordinates (etaleEvaluation G).1.toMul i.castSucc)) = (etaleEvaluation G).1.toMul := by
  have eq : Fin.lastCases 0 (fun i : Fin 6 => coordinates (etaleEvaluation G).1.toMul i.castSucc)
      = coordinates (etaleEvaluation G).1.toMul := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Fin.lastCases_last]
      exact (last_coordinate_zero G).symm
    · rw [Fin.lastCases_castSucc]
  rw [eq]
  exact decode_coordinates (supported_of_good (Edge01SelmerImage.etaleEvaluation_good G).1)

/-- This bounds the first projection; the edge criterion counts full triples. -/
theorem first_projection_card_le :
    Nat.card (Set.range (fun G : DivisorClass => (etaleEvaluation G).1.toMul)) ≤ 64 := by
  let project (G : DivisorClass) := (etaleEvaluation G).1.toMul
  let code (x : Set.range project) (i : Fin 6) := coordinates x.val i.castSucc
  have inj : Function.Injective code := by
    rintro ⟨_, G, rfl⟩ ⟨_, H, rfl⟩ h
    apply Subtype.ext
    change (fun i : Fin 6 => coordinates (etaleEvaluation G).1.toMul i.castSucc) =
      (fun i : Fin 6 => coordinates (etaleEvaluation H).1.toMul i.castSucc) at h
    change (etaleEvaluation G).1.toMul = (etaleEvaluation H).1.toMul
    rw [← reconstruct G, h, reconstruct H]
  have bound := Nat.card_le_card_of_injective code inj
  have size : Nat.card (Fin 6 → ZMod 2) = 64 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  exact bound.trans size.le

#print axioms last_coordinate_zero
#print axioms first_projection_card_le
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImageRational
