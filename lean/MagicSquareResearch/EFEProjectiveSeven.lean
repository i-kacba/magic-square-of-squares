import MagicSquareResearch.EFEProjectiveBridge

/-! Exact projective root tables over the auxiliary field with seven elements. -/

namespace ThreePrimeResidual.EFEProjective

def SquareLine (A : Option (ZMod 7)) : Prop :=
  A = none ∨ A = some 0 ∨ A = some 1 ∨ A = some (-1)

/-- B admits exactly the pairs of square-norm lines. D admits exactly the
pairs with matching norm class. The assertion is for existence of a sign
triple in the determinant equation. -/
theorem projective_table7 (d : Bool) : ∀ A C : Option (ZMod 7),
    (∃ s t v : Bool,
      determinant (columns d (representative A) (representative C)) s t v = 0) ↔
      if d then (SquareLine A ↔ SquareLine C) else (SquareLine A ∧ SquareLine C) := by
  cases d <;> unfold SquareLine <;> decide +kernel

def normResidue {R : Type*} [CommRing R] (z : Quad R) : R := z.re^2 + z.im^2

@[simp] theorem normResidue_reduce (l : ℕ) (z : G) :
    normResidue (reduce l z) = (normZ z : ZMod l) := by
  simp [normResidue, normZ]

private theorem norm_square_scale {K : Type*} [Field K] {x : K} (hx : x ≠ 0) (z : Quad K) :
    IsSquare (normResidue (scalar x*z)) ↔ IsSquare (normResidue z) := by
  have E : normResidue (scalar x*z) = x^2*normResidue z := by
    simp [normResidue, mul_pow, mul_add]
  rw [E]
  refine ⟨fun h => ?_, (IsSquare.sq x).mul⟩
  have h' := h.div (IsSquare.sq x)
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero _ hx)] at h'

private theorem square_line_norm : ∀ A : Option (ZMod 7),
    SquareLine A ↔ IsSquare (normResidue (representative A)) := by
  unfold SquareLine IsSquare
  decide +kernel

theorem determinant7_iff (d : Bool) {a c : Quad (ZMod 7)} (ha : a ≠ 0) (hc : c ≠ 0) :
    (∃ s t v : Bool, determinant (columns d a c) s t v = 0) ↔
      if d then (IsSquare (normResidue a) ↔ IsSquare (normResidue c))
      else (IsSquare (normResidue a) ∧ IsSquare (normResidue c)) := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨x,A,hx,hA⟩ := normalize_projective ha
  obtain ⟨y,C,hy,hC⟩ := normalize_projective hc
  have he (s t v : Bool) := eval_scale d x y (representative A) (representative C) s t v
  have hn : (x^8*y^4)^2 ≠ 0 := pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ hy))
  have aSquare : IsSquare (normResidue a) ↔ SquareLine A := by
    rw [hA, norm_square_scale hx, ← square_line_norm]
  have cSquare : IsSquare (normResidue c) ↔ SquareLine C := by
    rw [hC, norm_square_scale hy, ← square_line_norm]
  rw [aSquare, cSquare, ← projective_table7 d A C]
  simp only [hA, hC, he, mul_eq_zero, hn, false_or]

/-- At seven, B needs both norms to be square residues, and D needs equal
quadratic classes. The middle Gaussian prime is unrestricted by this test. -/
theorem layout_mod7 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (qo : q % 2 = 1)
    (hr : r.Prime) {d : Bool} {a b c : G}
    (na : normZ a = p) (nb : normZ b = q) (nc : normZ c = r)
    (ao : Odd (normZ a)) (co : Odd (normZ c)) (h : HasLayout d a b c) :
    if d then (IsSquare (p : ZMod 7) ↔ IsSquare (r : ZMod 7))
    else (IsSquare (p : ZMod 7) ∧ IsSquare (r : ZMod 7)) := by
  obtain ⟨s,t,v,he⟩ := layout_determinants hq qo nb ao co h
  have ht := (determinant7_iff d
    (reduce_ne_zero_of_prime_norm (l := 7) (by decide) hp na)
    (reduce_ne_zero_of_prime_norm (l := 7) (by decide) hr nc)).mp ⟨s,t,v,he 7⟩
  simpa only [normResidue_reduce, na, nc, Int.cast_natCast] using ht

theorem nonsquare_mod7 {p : ℕ} (h : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    ¬ IsSquare (p : ZMod 7) := by
  rcases h with h | h | h
  · have eq : (p : ZMod 7) = (3 : ℕ) := (ZMod.natCast_eq_natCast_iff' ..).mpr h
    rw [eq]
    unfold IsSquare
    decide +kernel
  · have eq : (p : ZMod 7) = (5 : ℕ) := (ZMod.natCast_eq_natCast_iff' ..).mpr h
    rw [eq]
    unfold IsSquare
    decide +kernel
  · have eq : (p : ZMod 7) = (6 : ℕ) := (ZMod.natCast_eq_natCast_iff' ..).mpr h
    rw [eq]
    unfold IsSquare
    decide +kernel

theorem no_B_of_mod7 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (qo : q % 2 = 1)
    (hr : r.Prime) {a b c : G}
    (na : normZ a = p) (nb : normZ b = q) (nc : normZ c = r)
    (ao : Odd (normZ a)) (co : Odd (normZ c))
    (hns : (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) ∨ (r % 7 = 3 ∨ r % 7 = 5 ∨ r % 7 = 6)) :
    ¬ HasLayout false a b c := by
  intro h
  have ht : IsSquare (p : ZMod 7) ∧ IsSquare (r : ZMod 7) :=
    layout_mod7 hp hq qo hr na nb nc ao co h
  exact hns.elim (fun h => nonsquare_mod7 h ht.1) (fun h => nonsquare_mod7 h ht.2)

end ThreePrimeResidual.EFEProjective
