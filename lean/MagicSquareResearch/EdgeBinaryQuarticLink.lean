import MagicSquareResearch.EdgeBinaryQuarticBranches
import MagicSquareResearch.EdgeBinaryQuarticComponents

/-! The retained Gaussian words supply the signed paired coordinates of the upper lift. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual
open MagicSquares.Witness.SmoothEdge

def edgeProduct (w : Fin 4 → G) : ℤ := plusRoot (w 3)*minusRoot (w 3)
def minusCorners (w : Fin 4 → G) : ℤ := 2*minusRoot (w 0)*minusRoot (w 1)
def plusCorners (w : Fin 4 → G) : ℤ := 2*plusRoot (w 0)*plusRoot (w 1)

private theorem paired_word_products {f : ℕ} {a b : ℤ} (fp : 0 < f)
    (edge : a+b=24*(f : ℤ)^2) (w : Fin 4 → G)
    (norm : ∀ j, normZ (w j) = (25:ℤ)*(f : ℤ)^2) (off : ∀ j, offset (w j) = directions a b j) :
    let F : ℚ := (f : ℚ)^2
    Paired (((a-b:ℤ):ℚ)/F) ((edgeProduct w:ℚ)/F) ((minusCorners w:ℚ)/F) ((plusCorners w:ℚ)/F) := by
  intro F
  have f0 : F ≠ 0 := by positivity
  have edgeQ : (a : ℚ)+(b : ℚ)=24*F := by
    simpa [F] using congrArg (fun z : ℤ => (z : ℚ)) edge
  have pos (j) : (plusRoot (w j) : ℚ)^2 = 25*F+(directions a b j : ℚ) := by
    have H := (word_square_roots (w j)).1
    rw [norm j, off j] at H
    simpa [F] using congrArg (fun z : ℤ => (z : ℚ)) H
  have neg (j) : (minusRoot (w j) : ℚ)^2 = 25*F-(directions a b j : ℚ) := by
    have H := (word_square_roots (w j)).2
    rw [norm j, off j] at H
    simpa [F] using congrArg (fun z : ℤ => (z : ℚ)) H
  have A : (edgeProduct w : ℚ)^2 = 625*F^2-((a : ℚ)-(b : ℚ))^2 := by
    push_cast [edgeProduct]
    rw [mul_pow, pos 3, neg 3]
    simp only [directions, Matrix.cons_val, Int.cast_sub]
    ring
  have B : (minusCorners w : ℚ)^2 = 676*F^2-((a : ℚ)-(b : ℚ))^2 := by
    push_cast [minusCorners]
    rw [mul_pow, mul_pow, neg 0, neg 1]
    simp only [directions, Matrix.cons_val]
    linear_combination ((a:ℚ)+(b:ℚ)-76*F)*edgeQ
  have C : (plusCorners w : ℚ)^2 = 5476*F^2-((a : ℚ)-(b : ℚ))^2 := by
    push_cast [plusCorners]
    rw [mul_pow, mul_pow, pos 0, pos 1]
    simp only [directions, Matrix.cons_val]
    linear_combination ((a:ℚ)+(b:ℚ)+124*F)*edgeQ
  unfold Paired
  refine ⟨?_,?_,?_⟩ <;> push_cast <;> rw [div_pow, div_pow]
  · rw [A, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero _ f0)]
  · rw [B, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero _ f0)]
  · rw [C, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero _ f0)]

private theorem sign_of_equal_squares {a b : ℚ} (h : a^2=b^2) :
    ∃ s : Bool, a=(signInt s : ℚ)*b := by
  have eq : (a-b)*(a+b)=0 := by linear_combination h
  rcases mul_eq_zero.mp eq with same | opp
  · exact ⟨true, by simpa [signInt] using sub_eq_zero.mp same⟩
  · exact ⟨false, by simpa [signInt] using eq_neg_of_add_eq_zero_left opp⟩

/-- Each paired coordinate of the chosen upper lift differs from the
corresponding product on the original words by one global sign. -/
theorem signed_upper_lift_from_words {f : ℕ} {a b : ℤ} (fp : 0 < f)
    (edge : a+b=24*(f : ℤ)^2) (w : Fin 4 → G)
    (norm : ∀ j, normZ (w j) = (25:ℤ)*(f : ℤ)^2) (off : ∀ j, offset (w j) = directions a b j)
    {t y : ℚ} (yn : y ≠ 0) (cubic : y^2=t*(t+51)*(t+4851))
    (quart : quartic t = (2*y*(((a-b:ℤ):ℚ)/(f : ℚ)^2))^2) :
    ∃ sa sb sc : Bool,
      signedA t y = ((signInt sa*edgeProduct w : ℤ) : ℚ)/(f : ℚ)^2 ∧
      signedB t y = ((signInt sb*minusCorners w : ℤ) : ℚ)/(f : ℚ)^2 ∧
      signedC t y = ((signInt sc*plusCorners w : ℤ) : ℚ)/(f : ℚ)^2 := by
  have W := paired_word_products fp edge w norm off
  dsimp only [Paired] at W
  have L := reconstructed_pairs yn cubic quart
  change Paired _ |signedA t y| |signedB t y| |signedC t y| at L
  simp only [Paired, sq_abs] at L
  obtain ⟨sa, A⟩ := sign_of_equal_squares (L.1.trans W.1.symm)
  obtain ⟨sb, B⟩ := sign_of_equal_squares (L.2.1.trans W.2.1.symm)
  obtain ⟨sc, C⟩ := sign_of_equal_squares (L.2.2.trans W.2.2.symm)
  exact ⟨sa,sb,sc,by simpa only [Int.cast_mul, mul_div_assoc] using A,
    by simpa only [Int.cast_mul, mul_div_assoc] using B, by simpa only [Int.cast_mul, mul_div_assoc] using C⟩

/-- Translate the equality of the two corner products into the first bit
of the endpoint class on the factored original words. -/
theorem corner_products_eq_iff_distinct_endpoints {e : ℕ} (he : 0 < e) (i : e.primeFactors)
    (odd : (i : ℕ) % 2 = 1) (w u : Fin 4 → G)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ l, normZ (π l) = (l : ℕ))
    (unit : ∀ j, (u j).norm.natAbs = 1)
    (factored : ∀ j, w j = u j * columnWords π (fun l => e.factorization l) idx j)
    (wn : ∀ j, normZ (w j) = (e : ℤ)^2)
    (az : (offset (w 0) : ZMod (i : ℕ)) ≠ 0) (bz : (offset (w 1) : ZMod (i : ℕ)) ≠ 0)
    (endA : idx i 0 = 0 ∨ idx i 0 = 2*e.factorization i)
    (endB : idx i 1 = 0 ∨ idx i 1 = 2*e.factorization i) :
    (minusCorners w : ZMod (i : ℕ)) = (plusCorners w : ZMod (i : ℕ)) ↔ idx i 0 ≠ idx i 1 := by
  obtain ⟨hp, pe, _⟩ := Nat.mem_primeFactors.mp i.property
  let _ : Fact (Nat.Prime (i : ℕ)) := ⟨hp⟩
  let p : ℕ := i
  obtain ⟨E, kill, survive⟩ := exists_split_eval hp odd (norm i)
  have EA := component_zero_iff_nonzero_index i π norm idx 0 (unit 0) (factored 0) E kill survive
  have EB := component_zero_iff_nonzero_index i π norm idx 1 (unit 1) (factored 1) E kill survive
  have two : (2 : ZMod p) ≠ 0 := by
    intro z
    have d := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp z)
    change p % 2 = 1 at odd
    have lo := hp.two_le
    change 2 ≤ p at lo
    omega
  have N (j) : (normZ (w j) : ZMod p) = 0 := by
    rw [wn,Int.cast_pow,Int.cast_natCast,(ZMod.natCast_eq_zero_iff e p).mpr pe,zero_pow (by decide)]
  have nonzero (j) (hz : (offset (w j) : ZMod p) ≠ 0) : (plusRoot (w j) : ZMod p) ≠ 0 := by
    intro z
    have H := congrArg (fun t : ℤ => (t : ZMod p)) (word_square_roots (w j)).1
    push_cast at H
    rw [N j, z, zero_pow (by decide), zero_add] at H
    exact hz H.symm
  have bit := corner_products_eq_iff_opposite E (w 0) (w 1) two (N 0) (N 1)
    (nonzero 0 az) (nonzero 1 bz)
  change _ ↔ idx i 0 ≠ idx i 1
  unfold minusCorners plusCorners
  constructor
  · intro h
    rcases bit.mp h with ⟨A,B⟩ | ⟨A,B⟩
    · have hA := EA.mp A
      have hB : idx i 1 = 0 := Classical.not_not.mp (mt EB.mpr B)
      omega
    · have hA : idx i 0 = 0 := Classical.not_not.mp (mt EA.mpr A)
      have hB := EB.mp B
      omega
  · intro ne
    apply bit.mpr
    by_cases A : idx i 0 = 0
    · exact Or.inr ⟨fun z => EA.mp z A, EB.mpr (by omega)⟩
    · exact Or.inl ⟨EA.mpr A, fun z => EB.mp z (by omega)⟩

#print axioms signed_upper_lift_from_words
#print axioms corner_products_eq_iff_distinct_endpoints

end MagicSquareCenter.EdgeBinaryQuartic
