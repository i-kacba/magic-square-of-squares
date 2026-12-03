import MagicSquareResearch.GlobalQuartet
import Mathlib

/-! Any four distinct conjugation choices from three extreme Gaussian blocks,
up to total conjugation and unit signs, violate the two layout equations. -/

namespace GlobalQuartet

def phase (x a : ℚ) : ℂ := (x:ℂ)+(a:ℂ)*Complex.I

/-- Both possible Gaussian real parts and both unit signs are permitted.
For a rational unit phase the latter, together with the sign of the real
part, allow either conjugate. -/
def Projects (z : ℂˣ) (a : ℚ) : Prop :=
  ∃ x : ℚ, x^2+a^2=1 ∧ ((z:ℂ)=phase x a ∨ (z:ℂ)= -phase x a)

theorem phase_re (x a : ℚ) : (phase x a).re = (x:ℝ) := by
  simp [phase,Complex.mul_re]

theorem phase_im (x a : ℚ) : (phase x a).im = (a:ℝ) := by
  simp [phase,Complex.mul_im]

theorem inverse_projects {z : ℂˣ} {a : ℚ} (p : Projects z a) : Projects z⁻¹ a := by
  obtain ⟨x,hx,h⟩ := p
  have inv : (phase x a)⁻¹= -phase (-x) a := by
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext
    · simp [Complex.mul_re,phase_re,phase_im]
      exact_mod_cast (show a*a+x*x=1 by nlinarith only [hx])
    · simp [Complex.mul_im,phase_re,phase_im]
      ring
  refine ⟨-x,by simpa using hx,?_⟩
  rcases h with h | h
  · right
    simpa only [Units.val_inv_eq_inv_val,h] using inv
  · left
    simp [Units.val_inv_eq_inv_val,h,inv]

theorem negative_projects {z : ℂˣ} {a : ℚ} (p : Projects z a) : Projects (-z) a := by
  obtain ⟨x,hx,h|h⟩ := p
  · exact ⟨x,hx,Or.inr (by simp [h])⟩
  · exact ⟨x,hx,Or.inl (by simp [h])⟩

private theorem abs_real_product {U V : ℂˣ} {a b : ℚ} (hU : Projects U a) (hV : Projects V b) :
    ∃ X Y : ℚ, X^2+a^2=1 ∧ Y^2+b^2=1 ∧
      |((↑(U*V):ℂ)).re| = ((|X*Y-a*b|:ℚ):ℝ) := by
  obtain ⟨X,hx,h⟩ := hU
  obtain ⟨Y,hy,k⟩ := hV
  refine ⟨X,Y,hx,hy,?_⟩
  have m : (phase X a*phase Y b).re = ((X*Y-a*b:ℚ):ℝ) := by
    simp [Complex.mul_re,phase_re,phase_im]
  rcases h with h|h <;> rcases k with k|k <;>
    simp only [Units.val_mul,h,k,neg_mul,mul_neg,neg_neg,Complex.neg_re,abs_neg,m,Rat.cast_abs]

private theorem no_product_one {A B C D : ℂˣ} {a b : ℚ} (ha : a≠0) (hb : b≠0)
    (hn : a≠b) (ho : a≠ -b)
    (hA : Projects A a) (hB : Projects B b) (hC : Projects C (a+b)) (hD : Projects D (a-b)) :
    A*B*C*D ≠ 1 := by
  intro h
  have he : A*B = C⁻¹*D⁻¹ := by
    calc A*B = (A*B*C*D)*(C⁻¹*D⁻¹) := by
           rw [mul_comm C⁻¹ D⁻¹,← mul_inv_rev,mul_assoc (A*B) C D]
           group
         _ = _ := by rw [h,one_mul]
  obtain ⟨X,Y,hx,hy,e⟩ := abs_real_product hA hB
  obtain ⟨Z,W,hz,hw,f⟩ := abs_real_product (inverse_projects hC) (inverse_projects hD)
  rw [he] at e
  apply signed_products_distinct ha hb hn ho hx hy hz hw
  exact_mod_cast e.symm.trans f

/-- Rational circle phases with the layout projections have no product ±1,
also after independently replacing any factors by their inverses. -/
theorem layout_product_nontrivial {A B C D : ℂˣ} {a b : ℚ} (ha : a≠0) (hb : b≠0)
    (hn : a≠b) (ho : a≠ -b)
    (hA : Projects A a) (hB : Projects B b) (hC : Projects C (a+b)) (hD : Projects D (a-b)) :
    A*B*C*D ≠ 1 ∧ A*B*C*D ≠ -1 := by
  refine ⟨no_product_one ha hb hn ho hA hB hC hD,?_⟩
  intro h
  exact no_product_one ha hb hn ho (negative_projects hA) hB hC hD (by simp [h])

/-- No character with each exponent equal to +1 or -1 takes a real
torsion value on a quartet satisfying both layout equations. -/
theorem signed_character_excluded {z : Fin 4 → ℂˣ} {a b : ℚ}
    (ha : a≠0) (hb : b≠0) (hn : a≠b) (ho : a≠ -b)
    (hp : ∀ j : Fin 4, Projects (z j) (![a,b,a+b,a-b] j)) (sign : Fin 4 → Bool) :
    let f (j : Fin 4) := if sign j then z j else (z j)⁻¹
    (∏ j, f j) ≠ 1 ∧ (∏ j, f j) ≠ -1 := by
  let f (j : Fin 4) := if sign j then z j else (z j)⁻¹
  change (∏ j, f j) ≠ 1 ∧ (∏ j, f j) ≠ -1
  have H (j : Fin 4) : Projects (f j) (![a,b,a+b,a-b] j) := by
    dsimp only [f]
    split <;> first | exact hp j | exact inverse_projects (hp j)
  rw [Fin.prod_univ_four]
  exact layout_product_nontrivial ha hb hn ho (H 0) (H 1) (H 2) (H 3)

/-- After reversing an entire orientation, the first block can always be
taken with the positive sign, leaving precisely these four types. -/
def threeChoices (P Q T : ℂˣ) : Fin 4 → ℂˣ :=
  ![P*Q*T, P*Q*T⁻¹, P*Q⁻¹*T, P*Q⁻¹*T⁻¹]

private def diagonal (j : Fin 4) : Bool := j=0 ∨ j=3

private theorem rectangle_identity {G : Type*} [CommGroup G] {a b c d : G} (h : a*d=b*c) :
    a*b⁻¹*c⁻¹*d=1 := by
  calc a*b⁻¹*c⁻¹*d = (a*d)*(b⁻¹*c⁻¹) := by
         rw [mul_assoc a b⁻¹ c⁻¹,mul_right_comm a (b⁻¹*c⁻¹) d]
       _ = (b*c)*(b⁻¹*c⁻¹) := by rw [h]
       _ = (b*b⁻¹)*(c*c⁻¹) := mul_mul_mul_comm _ _ _ _
       _ = 1 := by simp

theorem three_block_exclusion (P Q T : ℂˣ) (σ : Equiv.Perm (Fin 4))
    {a b : ℚ} (ha : a≠0) (hb : b≠0) (hn : a≠b) (ho : a≠ -b) :
    ¬∀ j : Fin 4, Projects (threeChoices P Q T (σ j)) (![a,b,a+b,a-b] j) := by
  intro h
  let f (i : Fin 4) := if diagonal i then threeChoices P Q T i else (threeChoices P Q T i)⁻¹
  have hf : ∀ j : Fin 4, Projects (f (σ j)) (![a,b,a+b,a-b] j) := by
    intro j
    dsimp only [f]
    split <;> first | exact h j | exact inverse_projects (h j)
  have he : ∏ j, f (σ j) = 1 := by
    rw [Equiv.prod_comp σ f,Fin.prod_univ_four]
    change (P*Q*T)*(P*Q*T⁻¹)⁻¹*(P*Q⁻¹*T)⁻¹*(P*Q⁻¹*T⁻¹) = 1
    have m : (P*Q*T)*(P*Q⁻¹*T⁻¹)=(P*Q*T⁻¹)*(P*Q⁻¹*T) := by ac_rfl
    exact rectangle_identity m
  exact no_product_one ha hb hn ho (hf 0) (hf 1) (hf 2) (hf 3)
    (by simpa only [Fin.prod_univ_four] using he)

#print axioms layout_product_nontrivial
#print axioms signed_character_excluded
#print axioms three_block_exclusion

end GlobalQuartet
