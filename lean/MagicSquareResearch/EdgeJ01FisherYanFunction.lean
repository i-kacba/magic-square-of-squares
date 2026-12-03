import MagicSquareResearch.EdgeJ01FisherYan

/-! The selected primitive numerator and its finite-place support. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan

def gammaCoefficients : List ℤ :=
  [-210479547059,242152934314022043683232153600,-719418993518686920560640,-4118437365033926398464000,
   -163456024468396154880,15092925579091217088,3344553544074980160,
   -8076369625564706137441566720,-904252420273785558132326400,-25352841491975764457349120]

/-- Monomials are ordered x₁², x₂², x₃², x₄², x₁x₂, x₁x₃,
x₁x₄, x₂x₃, x₂x₄, x₃x₄. -/
def gamma (x : Fin 4 → ℚ) : ℚ :=
  (gammaCoefficients.zip [x 0^2,x 1^2,x 2^2,x 3^2,x 0*x 1,x 0*x 2,x 0*x 3,
    x 1*x 2,x 1*x 3,x 2*x 3]).foldl (fun s (c,m) => s+(c : ℚ)*m) 0

theorem primitive_numerator :
    gammaCoefficients.foldl (fun g z => Nat.gcd g z.natAbs) 0 = 1 := by
  decide +kernel

/-- The arithmetic of the discriminants and resultant squares of the
four displayed factors of the sextic. -/
theorem sextic_discriminant_support :
    (3 : ℕ)^10*1680*24640*20^2*77^2*21^2*80^2*289^2 =
      2^22*3^13*5^6*7^6*11^3*17^4 := by
  decide +kernel

theorem epsilon_integral_away :
    ∀ i j : Fin 6, (H0 i j).den ∣ (39270 : ℕ)^24 := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem seven_splitting_residue : (-3 : ZMod 7) = 2^2 := by
  decide +kernel

#print axioms primitive_numerator
#print axioms sextic_discriminant_support
#print axioms epsilon_integral_away
#print axioms seven_splitting_residue

end MagicSquares.Witness.EdgeSieve.EdgeJ01FisherYan
