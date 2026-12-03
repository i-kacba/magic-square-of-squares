import MagicSquareResearch.EFERungeBDExplicit
import MagicSquareResearch.EFERungeBDPhysical

namespace ThreePrimeResidual.EFERungeBD
open FullPrime EFEFullPrime EFEPhaseTorus EFEPhaseFibers

/-- The Gaussian value and its absolute bound at any physical prime lift of the determinant. -/
theorem gaussian_value (d s t v : Bool) {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p ≠ r)
    (po : p % 2 = 1) (ro : r % 2 = 1) {a c : G} (na : normZ a = p) (nc : normZ c = r)
    (h : EFECoordinate.determinant (if d then .D else .B) a c s t v = 0) :
    ∃ z : G, eval (phase a) (phase c) (functionTerms d (signed s 1) (signed t 1) (signed v 1)) = emb z
      ∧ ‖(z : ℂ)‖ ≤ (if d then 738 else 182) := by
  obtain ⟨z,Z,B⟩ := bounded_of_presentations hp hr pr po ro na nc
    _ _ (presentation_support d s t v)
    (physical_evaluation d s t v (generator_ne hp na) (generator_ne hr nc) h)
  refine ⟨z,Z,?_⟩
  have m := mass_bound d s t v
  cases d <;> simp only [Bool.false_eq_true, if_false, if_true] at m ⊢
  · exact B.trans (by exact_mod_cast m)
  · exact B.trans (by exact_mod_cast m)

#print axioms gaussian_value

end ThreePrimeResidual.EFERungeBD
