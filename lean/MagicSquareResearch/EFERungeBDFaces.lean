import MagicSquareResearch.EFERungeBDReduction

/-! Transfer of the two regular phases to the actual exceptional components. -/
namespace ThreePrimeResidual.EFERungeBD

open FullPrime EFEFullPrime EFEPhaseTorus EFEPhaseFibers

private theorem phase_mul_den {a : G} (ha : a ≠ 0) : phase a * emb ((star a)^2) = emb (a^2) := by
  unfold phase
  exact div_mul_cancel₀ _ (emb_ne (pow_ne_zero _ (by simpa using ha)))

private theorem phase_inv_mul_num {a : G} (ha : a ≠ 0) : (phase a)⁻¹ * emb (a^2) = emb ((star a)^2) := by
  unfold phase
  rw [inv_div]
  exact div_mul_cancel₀ _ (emb_ne (pow_ne_zero _ ha))

private noncomputable def unitQuotient {R : Type*} [CommRing R] {A B : R}
    (a : IsUnit A) (b : IsUnit B) : Rˣ := a.unit*b.unit⁻¹

private theorem unitQuotient_mul {R : Type*} [CommRing R] {A B : R}
    (a : IsUnit A) (b : IsUnit B) : (unitQuotient a b : R) * B = A := by
  calc
    _ = (↑(unitQuotient a b * b.unit) : R) := by simp
    _ = A := by rw [show unitQuotient a b * b.unit = a.unit by simp [unitQuotient, mul_assoc], a.unit_spec]

private theorem unitQuotient_inv_mul {R : Type*} [CommRing R] {A B : R}
    (a : IsUnit A) (b : IsUnit B) : (↑(unitQuotient a b)⁻¹ : R) * A = B := by
  calc
    _ = (↑((unitQuotient a b)⁻¹ * a.unit) : R) := by simp
    _ = B := by rw [show (unitQuotient a b)⁻¹ * a.unit = b.unit by simp [unitQuotient, mul_assoc], b.unit_spec]

/-- The first coordinate reduces to zero, and the other phase is a unit.
Both the determinant and the Runge function can be passed as `l`. -/
theorem reduction_of_norm_unit {p : ℕ} {a c : G} (an : a≠0) (cn : c≠0)
    (P : Component p a) (U : IsUnit (P.f c) ∧ IsUnit (P.f (star c))) :
    ∃ Y : (ZMod (p^2))ˣ, ∀ (l : EFERunge.Form) (n : ℕ) (_hl : inBox l n) (w : G),
      EFERunge.evaluate l (phase a) (phase c) (phase c)⁻¹ = emb w →
      EFERunge.evaluate l 0 (Y : ZMod (p^2)) (↑Y⁻¹ : ZMod (p^2)) = P.f w := by
  have cu : IsUnit (P.f (c^2)) := by simpa using U.1.pow 2
  have cv : IsUnit (P.f ((star c)^2)) := by simpa using U.2.pow 2
  have au : IsUnit (P.f ((star a)^2)) := by simpa using P.other.pow 2
  refine ⟨unitQuotient cu cv,?_⟩
  intro l n hl w hw
  exact reduce_value P.f l n hl (phase_mul_den an)
    (phase_mul_den cn) (phase_inv_mul_num cn)
    (by simpa using P.kill.symm) (unitQuotient_mul cu cv) (unitQuotient_inv_mul cu cv) au cv cu hw

theorem exceptional_reduction {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (pr : p ≠ r)
    {a c : G} (na : normZ a = p) (nc : normZ c = r) (P : Component p a) :
    ∃ Y : (ZMod (p^2))ˣ, ∀ (l : EFERunge.Form) (n : ℕ) (_hl : inBox l n) (w : G),
      EFERunge.evaluate l (phase a) (phase c) (phase c)⁻¹ = emb w →
      EFERunge.evaluate l 0 (Y : ZMod (p^2)) (↑Y⁻¹ : ZMod (p^2)) = P.f w :=
  reduction_of_norm_unit (generator_ne hp na) (generator_ne hr nc) P (norm_units hp hr pr nc P.f)

#print axioms reduction_of_norm_unit
#print axioms exceptional_reduction

end ThreePrimeResidual.EFERungeBD
