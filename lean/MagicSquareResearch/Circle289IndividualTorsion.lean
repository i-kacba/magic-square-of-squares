import MagicSquareResearch.Circle289Individual

/-! Exact good-reduction counts and the exceptional four-torsion coordinates. -/
namespace MagicSquareCircle289Individual

/-- Count the point at infinity and every affine solution in the prime field. -/
def reductionCount (p : ℕ) [NeZero p] (d : ℤ) : ℕ :=
  1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter
    (fun P => P.2^2=P.1*(P.1-64*(d:ZMod p))*(P.1-289*(d:ZMod p)))).card

theorem reduction_counts :
    (reductionCount 11 (-1),reductionCount 13 (-1))=(8,16) ∧
    (reductionCount 11 119,reductionCount 13 119)=(16,12) ∧
    (reductionCount 11 161,reductionCount 13 161)=(8,12) ∧
    (reductionCount 11 (-391),reductionCount 29 (-391))=(16,28) := by
  decide +kernel

/-- Both exceptional abscissae are rational and their tangent doubles have x=0. -/
theorem order_four_coordinates :
    ∀ x y : ℚ, ((x=136 ∧ y=3400) ∨ (x= -136 ∧ y=1224)) →
      y^2=x*(x+64)*(x+289) ∧
      ((3*x^2+706*x+18496)/(2*y))^2-353-2*x=0 := by
  rintro x y (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> norm_num

#print axioms reduction_counts
#print axioms order_four_coordinates
end MagicSquareCircle289Individual
