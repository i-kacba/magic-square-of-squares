import MagicSquareResearch.CircleVariableSplit3721
import MagicSquareResearch.CircleVariableSplitCounterexample
/-! Audit the general reductions, both signed witnesses, and the explicit PARI boundary. -/
open MagicSquareCircleVariableSplit
#print axioms MagicSquareCircleVariableSplit.corners_iff_parameter
#print axioms MagicSquareCircleVariableSplit.primitive_parameter
#print axioms MagicSquareCircleVariableSplit.primitive_triangle
#print axioms MagicSquareCircleVariableSplit.triangle_identity
#print axioms MagicSquareCircleVariableSplit.split_identity
#print axioms MagicSquareCircleVariableSplit.circle_iff_quartic_square
#print axioms MagicSquareCircleVariableSplit.rotation
#print axioms MagicSquareCircleVariableSplit.rotated_parameter
#print axioms MagicSquareCircleVariableSplit.transport
#print axioms MagicSquareCircleVariableSplit.twist_map
#print axioms MagicSquareCircleVariableSplit.signed_classes
#print axioms MagicSquareCircleVariableSplit.supported_lift
#print axioms MagicSquareCircleVariableSplit.support_nonzero
#print axioms MagicSquareCircleVariableSplit.filtered_classes
#print axioms MagicSquareCircleVariableSplit.individual_of_axis_curves
#print axioms MagicSquareCircleVariableSplit.classes3721
#print axioms MagicSquareCircleVariableSplit.covers3721
#print axioms MagicSquareCircleVariableSplit.individual3721_of_points
#print axioms MagicSquareCircleVariableSplit.full3721_of_points
#print axioms MagicSquareCircleVariableSplit.both_signs_nonaxial
#print axioms MagicSquareCircleVariableSplit.sign_criterion_fails
example : quartic (4:ℤ) 13 16 69 = 162316^2 ∧ partner (4:ℤ) 13 16 69 = 422355384801 ∧
    -quartic (4:ℤ) 13 4 5 = 3024^2 ∧ -partner (4:ℤ) 13 4 5 = 15409471 := by decide +kernel
#print Points3721
#check @individual_of_axis_curves
#check @full3721_of_points
#check @sign_criterion_fails
