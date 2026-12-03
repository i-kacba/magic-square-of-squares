import MagicSquareResearch.EFERungeACSmallCharts
import MagicSquareResearch.EFERungeBDPhysical

/-! Integral bounded values for each physical A and C orientation. -/
namespace ThreePrimeResidual.EFERungeAC

open FullPrime EFEFullPrime EFEPhaseTorus EFEPhaseFibers EFERungeBD

private theorem removed_ne {x y : K} (axis : Factor)
    (h₁ : x*y ≠ 1) (h₂ : x*y ≠ -1) : removed x y axis ≠ 0 := by
  cases axis with
  | none => exact one_ne_zero
  | plus => exact fun e => h₂ (eq_neg_of_add_eq_zero_left e)
  | minus => exact sub_ne_zero.mpr h₁

theorem curve_zero (d s t v : Bool) {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pr : p ≠ r) (po : p%2=1) {a c : G} (na : normZ a=p) (nc : normZ c=r)
    (det : EFECoordinate.determinant (if d then .C else .A) a c s t v=0) :
    eval (phase a) (phase c) (curve d s t v)=0 := by
  have E := equation_of_det _ (generator_ne hp na) (generator_ne hr nc) s t v det
  rw [factorization d s t v] at E
  obtain ⟨H₁,H₂⟩ := off_axes hp hr pr po na nc
  exact (mul_eq_zero.mp E).resolve_left (removed_ne _ H₁ H₂)

theorem bounded_value (d s t v : Bool) {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (pr : p≠r) (po : p%2=1) (ro : r%2=1) {a c : G} (na : normZ a=p) (nc : normZ c=r)
    (det : EFECoordinate.determinant (if d then .C else .A) a c s t v=0) :
    ∃ z : G, eval (phase a) (phase c) (small d s t v)=emb z ∧ ‖(z:ℂ)‖≤(limit d s t v:ℝ) := by
  have zero := curve_zero d s t v hp hr pr po na nc det
  have nz {z : G} (hz : z≠0) : phase z≠0 :=
    div_ne_zero (emb_ne (pow_ne_zero _ hz)) (emb_ne (pow_ne_zero _ (by simpa using hz)))
  have E (j : Chart) : eval (phase a) (phase c) (charts d s t v j) =
      eval (phase a) (phase c) (small d s t v) := by
    simp [charts,eval_normalize, eval_multiply _ _ (nz (generator_ne hp na)) (nz (generator_ne hr nc)),zero]
  simpa only [mass_exact] using bounded_of_presentations hp hr pr po ro na nc
    _ _ (support d s t v) E

#print axioms curve_zero
#print axioms bounded_value
end ThreePrimeResidual.EFERungeAC
