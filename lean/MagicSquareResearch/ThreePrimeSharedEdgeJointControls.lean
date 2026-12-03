import MagicSquareResearch.ThreePrimeSharedEdgeJointExact

/-! Independent arithmetic controls for the sign and finite tests. -/
namespace ThreePrimeResidual.SharedEdge.JointInterior

private def mixed : G := ⟨1,2069⟩

/-- Two local skew norms can carry different signs. No single norm
gets the product of the two squared moduli in this example. -/
theorem mixed_sign_control :
    (25:ℤ)∣normZ (2*mixed-star mixed) ∧
    (169:ℤ)∣normZ (2*mixed+star mixed) ∧
    ¬((4225:ℤ)∣normZ (2*mixed-star mixed) ∨ (4225:ℤ)∣normZ (2*mixed+star mixed)) := by
  decide +kernel

private def sampleR : G := ⟨2,1⟩
private def sampleX : G := ⟨3,2⟩
private def sampleB : Fin 3 → G := ![sampleX^2,(star sampleX)^2,⟨17,24⟩]
private def allPlus : Fin 3 → ℤ := fun _ => 1

/-- An arithmetic triple recovers a genuine fourth power from the first
equation and fails the squared test coming from the exceptional edge. -/
theorem exceptional_equation_control :
    (retainedSum allPlus sampleB*sampleR^4).im=0 ∧
    primitiveFactor (retainedSum allPlus sampleB)=1 ∧
    normZ (retainedSum allPlus sampleB)=5^4 ∧
    ((sharedDifference allPlus sampleB*star (retainedSum allPlus sampleB)).im)^2
      ≠ normZ (retainedSum allPlus sampleB)*sampleX.im^2 := by
  decide +kernel

#print axioms mixed_sign_control
#print axioms exceptional_equation_control
end ThreePrimeResidual.SharedEdge.JointInterior

