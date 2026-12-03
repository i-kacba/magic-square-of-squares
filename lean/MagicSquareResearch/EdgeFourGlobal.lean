import MagicSquareResearch.EdgeFourGlobalLocal
import MagicSquareResearch.WitnessEdgeSieveFinal

/-! Two entire squareclass covers for the edge 24/25 are impossible. -/

namespace MagicSquares.Witness.EdgeSieve

open MagicSquareDescent195

private def coverProduct (m n : ℤ) : ℤ :=
  (5049*n-m)*(m+2499*n)*(m+99*n)*(m-49*n)

private theorem coverProduct_pos {m n : ℤ} (hn : 0 < n) (hl : 49*n < m) (hu : m < 5049*n) :
    0 < coverProduct m n := by
  unfold coverProduct
  have hm : 0 < m := by linarith
  have h₀ : 0 < 5049*n-m := by linarith
  have h₃ : 0 < m-49*n := by linarith
  positivity

private theorem coverProduct_square {c k : Tuple} {m n : ℤ}
    (hc : c = leftClass ∨ c = rightClass)
    (hf : ∀ i, factors m n i = (c i : ℤ)*(k i : ℤ)^2) :
    IsSquare (coverProduct m n) := by
  change IsSquare (factors m n 0 * factors m n 1 * factors m n 2 * factors m n 3)
  simp only [hf]
  rcases hc with rfl | rfl
  · refine ⟨962*(k 0 : ℤ)*(k 1 : ℤ)*(k 2 : ℤ)*(k 3 : ℤ), ?_⟩
    change (2 : ℤ)*(k 0 : ℤ)^2 * (13*(k 1 : ℤ)^2) * (37*(k 2 : ℤ)^2) *
      (962*(k 3 : ℤ)^2) = _
    ring
  · refine ⟨539682*(k 0 : ℤ)*(k 1 : ℤ)*(k 2 : ℤ)*(k 3 : ℤ), ?_⟩
    change (539682 : ℤ)*(k 0 : ℤ)^2 * (1887*(k 1 : ℤ)^2) * (143*(k 2 : ℤ)^2) *
      (2*(k 3 : ℤ)^2) = _
    ring

private theorem other_factor_square {a b : ℤ} (h : IsSquare (a*b)) (ha : IsSquare a)
    (hn : a*b ≠ 0) : IsSquare b := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨s, hs⟩ := ha
  have hsn : (s : ℚ) ≠ 0 := by
    intro hz
    have hz' : s = 0 := by exact_mod_cast hz
    apply hn
    simp [hs, hz']
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨(r : ℚ)/s, ?_⟩
  have eq : (a : ℚ)*(b : ℚ) = (r : ℚ)*r := by exact_mod_cast hr
  have es : (a : ℚ) = (s : ℚ)*s := by exact_mod_cast hs
  rw [es] at eq
  field_simp
  linear_combination eq

private theorem flipped_residual {m n y : ℤ} (hy : y ≠ 0) (hp : coverProduct m n ≠ 0)
    (hs : IsSquare (coverProduct m n)) (hr : Residual m n y) : Residual m n (-y) := by
  have h := hr.1
  unfold cubic at h
  have eA : testA m n y * testA m n (-y) = y^2 * coverProduct m n := by
    unfold testA coverProduct
    linear_combination 2500 * y^2 * h
  have eB : testB m n y * testB m n (-y) = (2*y)^2 * coverProduct m n := by
    unfold testB coverProduct
    linear_combination 10816 * y^2 * h
  have eC : testC m n y * testC m n (-y) = (2*y)^2 * coverProduct m n := by
    unfold testC coverProduct
    linear_combination 87616 * y^2 * h
  refine ⟨by simpa using hr.1, ?_, ?_, ?_⟩
  · apply other_factor_square _ hr.2.1 _
    · rw [eA]; exact ((isSquare_iff_exists_sq _).mpr ⟨y, rfl⟩).mul hs
    · rw [eA]; exact mul_ne_zero (pow_ne_zero _ hy) hp
  · apply other_factor_square _ hr.2.2.1 _
    · rw [eB]; exact ((isSquare_iff_exists_sq _).mpr ⟨2*y, rfl⟩).mul hs
    · rw [eB]; exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by decide) hy)) hp
  · apply other_factor_square _ hr.2.2.2 _
    · rw [eC]; exact ((isSquare_iff_exists_sq _).mpr ⟨2*y, rfl⟩).mul hs
    · rw [eC]; exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (by decide) hy)) hp

private theorem kummer_squares {m n y d : ℤ} {q : ℚ} (hn : n ≠ 0) (hq : q ≠ 0)
    (hx : (m : ℚ)/n = (d : ℚ)*q^2) (he : y^2 = cubic m n) :
    IsSquare (d * (m*n)) ∧ IsSquare (d * ((m+51*n)*(m+4851*n))) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hm := (div_eq_iff hn').mp hx
  have hy : (y : ℚ)^2 = cubic (m : ℚ) (n : ℚ) := by
    unfold cubic at he ⊢
    exact_mod_cast he
  constructor <;> apply Rat.isSquare_intCast_iff.mp
  · refine ⟨(d : ℚ)*n*q, ?_⟩
    push_cast
    rw [hm]
    ring
  · refine ⟨(y : ℚ)/((n : ℚ)*q), ?_⟩
    push_cast
    rw [← pow_two, div_pow]
    apply (eq_div_iff (pow_ne_zero _ (mul_ne_zero hn' hq))).mpr
    unfold cubic at hy
    calc
      _ = (n : ℚ) * ((d : ℚ)*q^2*(n : ℚ)) * ((m : ℚ)+51*n) * ((m : ℚ)+4851*n) := by ring
      _ = (y : ℚ)^2 := by rw [← hm, hy]

/-- Excludes the two covers by a single global class, with no bound on the height. -/
theorem no_open_cover {c k : Tuple} {m n y : ℤ}
    (hc : c = leftClass ∨ c = rightClass) (cp : IsCoprime m n)
    (hn : 0 < n) (hl : 49*n < m) (hu : m < 5049*n)
    (hf : ∀ i, factors m n i = (c i : ℤ)*(k i : ℤ)^2) (hr : Residual m n y) :
    False := by
  have hm : 0 < m := by linarith
  have hy : y ≠ 0 := by
    have hpos : 0 < cubic m n := by unfold cubic; positivity
    intro hz
    exact hpos.ne' (by simpa [hz] using hr.1.symm)
  have hflip := flipped_residual hy (coverProduct_pos hn hl hu).ne'
    (coverProduct_square hc hf) hr
  let x : ℚ := (m : ℚ)/n
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hx : 0 < x := by dsimp [x]; positivity
  have he : ((y : ℚ)/(n : ℚ)^2)^2 = x * (x+51) * (x+4851) := by
    have h : (y : ℚ)^2 = cubic (m : ℚ) (n : ℚ) := by
      have hc := hr.1
      unfold cubic at hc ⊢
      exact_mod_cast hc
    unfold cubic at h
    dsimp [x]
    field_simp
    linear_combination h
  have he' : ((y : ℚ)/(n : ℚ)^2)^2 = x^3 + (4902 : ℚ)*x^2 + (247401 : ℚ)*x := by
    rw [he]
    ring
  obtain ⟨d, hsf, hd, hq, q, eq⟩ :=
    quartic_of_point (a := 4902) (b := 247401) hx.ne' he'
  have dp : 0 < d := by
    have hpos : 0 < (d : ℚ) := by
      by_contra! h
      rw [eq] at hx
      exact (mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg q)).not_gt hx
    exact_mod_cast hpos
  have qn : q ≠ 0 := by
    intro hq
    apply hx.ne'
    simp [eq, hq]
  exact conflicting_characters hc cp hf hr hflip hd (kummer_squares hn.ne' qn eq hr.1)
    (kummer_same_character dp hsf hd hq)

theorem open_cover_has_one_of_two_classes {c k : Tuple} {m y : ℤ} {n : ℕ}
    (hc : values c ∈ survivors) (cp : m.natAbs.Coprime n) (hn : 0 < n)
    (hl : 49*(n : ℤ) < m) (hu : m < 5049*(n : ℤ))
    (hf : ∀ i, factors m (n : ℤ) i = (c i : ℤ)*(k i : ℤ)^2)
    (hr : Residual m (n : ℤ) y) :
    values c = [15,42,2,35] ∨ values c = [935,238,22,35] := by
  have cp' : IsCoprime m (n : ℤ) := Int.isCoprime_iff_nat_coprime.mpr (by simpa using cp)
  have hList (d : Tuple) (h : values c = values d) : c = d := by
    simp only [values, List.cons.injEq, and_true] at h
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  simp only [survivors, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h
  · exact (no_open_cover (Or.inl (hList leftClass h)) cp' (by exact_mod_cast hn) hl hu hf hr).elim
  · exact Or.inl h
  · exact Or.inr h
  · exact (no_open_cover (Or.inr (hList rightClass h)) cp' (by exact_mod_cast hn) hl hu hf hr).elim

#print axioms no_open_cover
#print axioms open_cover_has_one_of_two_classes

end MagicSquares.Witness.EdgeSieve
