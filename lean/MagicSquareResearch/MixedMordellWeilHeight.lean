import MagicSquareResearch.MixedMordellWeilCoordinates
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization

/-! Northcott finiteness for the logarithmic height of the mixed Kummer coordinates. -/
namespace MagicSquareCenter.MixedMordellWeil

open MixedCantorGeometry
noncomputable section

def kummerHeight (G : AffinePicard) : ℝ := Projectivization.logHeight (kummer G)

theorem kummerHeight_nonneg (G : AffinePicard) : 0≤kummerHeight G :=
  Projectivization.logHeight_nonneg _

private theorem coordinate_height_le (A : MixedCantorLog.Chart) (i : Fin 4) :
    Height.logHeight₁ (coordinates A i) ≤ Height.logHeight (coordinates A) := by
  obtain ⟨j,hj⟩ := coordinates_has_one A
  let f : Fin 2 → Fin 4 := ![i,j]
  have E : coordinates A ∘ f = ![coordinates A i,1] := by
    funext k
    fin_cases k <;> simp [f,hj]
  rw [Height.logHeight₁_eq_logHeight,←E]
  exact Height.logHeight_comp_le f _

private theorem finite_coordinate_fiber (v : Fin 4 → ℚ) :
    {G : AffinePicard | coordinates (reducedChart G)=v}.Finite := by
  let S := {G : AffinePicard | coordinates (reducedChart G)=v}
  change S.Finite
  by_cases hn : S.Nonempty
  · obtain ⟨G,hG⟩ := hn
    have H : ({G,-G} : Set AffinePicard).Finite := by simp
    apply H.subset
    intro W hW
    have E : coordinates (reducedChart W)=coordinates (reducedChart G) :=
      hW.trans hG.symm
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using reduced_coordinates_eq_or_neg E
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact Set.finite_empty

/-- Bounded Kummer height leaves only finitely many rational Jacobian classes.
The projective tuple has a coordinate equal to one, so each rational
coordinate has bounded one-coordinate height. -/
theorem northcott_kummerHeight : Northcott kummerHeight where
  finite_le bound := by
    let B : Set ℚ := {q | Height.logHeight₁ q≤bound}
    have finiteB : B.Finite := Northcott.finite_le (h := Height.logHeight₁ (K:=ℚ)) bound
    let _ : Finite B := finiteB.to_subtype
    let S := {G : AffinePicard | kummerHeight G≤bound}
    let f (G : AffinePicard) := coordinates (reducedChart G)
    let values (v : Fin 4 → B) : Fin 4 → ℚ := fun i => v i
    have imageFinite : (f '' S).Finite := by
      apply (Set.finite_range values).subset
      rintro _ ⟨G,hG,rfl⟩
      change kummerHeight G≤bound at hG
      rw [kummerHeight,kummer,Projectivization.logHeight_mk] at hG
      have bounded (i : Fin 4) : f G i∈B :=
        (coordinate_height_le (reducedChart G) i).trans hG
      exact ⟨fun i => ⟨f G i,bounded i⟩,rfl⟩
    exact Set.Finite.of_finite_fibers f imageFinite
      (fun v _ => (finite_coordinate_fiber v).inter_of_right _)

#print axioms northcott_kummerHeight

end
end MagicSquareCenter.MixedMordellWeil

