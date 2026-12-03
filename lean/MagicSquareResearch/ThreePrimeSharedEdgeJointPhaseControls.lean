import MagicSquareResearch.ThreePrimeSharedEdgeJointPhaseForms

/-! Controls for the orbit count and the two choices of shared word. -/
namespace ThreePrimeResidual.SharedEdge.JointPhase

/-- Corner exchange stabilizes the two equal-sign edge representatives. -/
theorem orbit_sizes_control :
    (List.ofFn fun k : Fin 7 =>
      (Finset.univ.filter (fun o : Orientation => separate o ∧ orbit o=k)).card)
      = [32,32,32,32,16,32,16] := by
  decide +kernel

private def z : QI := ⟨3/5,4/5⟩
private def w : QI := ⟨5/13,12/13⟩

/-- On exact norm-one inputs, changing the shared word or the sign
assignment changes the squared test. -/
theorem phase_choice_control :
    z.norm=1 ∧ w.norm=1 ∧
    evaluate z w (canonical 5) (pivotPhase z w).im ≠
      evaluate z w (canonical 5) (legPhase z w).im ∧
    evaluate z w (canonical 4) (legPhase z w).im ≠
      evaluate z w (canonical 5) (legPhase z w).im := by
  decide +kernel

#print axioms orbit_sizes_control
#print axioms phase_choice_control
end ThreePrimeResidual.SharedEdge.JointPhase

