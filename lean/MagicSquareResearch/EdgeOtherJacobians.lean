import MagicSquareResearch.EdgeRichelotLocal

/-! Common monic and Richelot models, and isogeny separation by Frobenius traces. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians

open EdgeGenusTwo

def scale (m : QuotientModel) : ℤ := m.twist*m.a*m.c

def coefficientA (m : QuotientModel) : ℤ := m.twist^2*m.a*m.c^2*m.b

def coefficientB (m : QuotientModel) : ℤ := m.twist^2*m.c*m.a^2*m.d

def monic {K : Type*} [CommRing K] (a b z : K) : K := z*(z^2+a)*(z^2+b)

theorem normalize {K : Type*} [CommRing K] (m : QuotientModel) (x : K) :
    (scale m : K)^4 * quintic m x =
      monic (coefficientA m : K) (coefficientB m : K) ((scale m : K)*x) := by
  simp only [scale, coefficientA, coefficientB, quintic, monic, Int.cast_mul, Int.cast_pow]
  ring

theorem bracket_model (a b x z : ℚ) :
    x*(2*(b-a)*z) + (x^2+a)*(z^2-b) + (x^2+b)*(a-z^2) = -(b-a)*(x-z)^2 := by
  ring

theorem dual_model (a b z : ℚ) :
    4^2 * (-2*(-z/2)*((-z/2)^2-a)*((-z/2)^2-b)) = monic (-4*a) (-4*b) z := by
  unfold monic
  ring

theorem monic_nonsplit : ∀ i : Fin 6, let a : ℚ := coefficientA (models i)
    let b : ℚ := coefficientB (models i)
    a*b*(a-b) ≠ 0 ∧ ¬ IsSquare (-a) ∧ ¬ IsSquare (-b) ∧
      ¬ IsSquare (4*a) ∧ ¬ IsSquare (4*b) := by
  decide +kernel

def frobeniusTrace (m : QuotientModel) (p : ℕ) : ℤ := (p : ℤ)+1-(fieldCount m p : ℤ)

private def indices : List (Fin 6) := [0,1,2,3,4,5]
private def tracePrimes : List ℕ := [13,29,37]

theorem separating_traces :
    (∀ i : Fin 6, goodPrime (models i) 13 ∧ goodPrime (models i) 29 ∧ goodPrime (models i) 37) ∧
    indices.map (fun i => tracePrimes.map (frobeniusTrace (models i))) =
      [[2,0,0],[0,2,-6],[-6,10,14],[-6,-10,14],[0,2,6],[-2,4,0]] := by
  unfold goodPrime
  decide +kernel

#print axioms normalize
#print axioms bracket_model
#print axioms dual_model
#print axioms monic_nonsplit
#print axioms separating_traces

end MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians
