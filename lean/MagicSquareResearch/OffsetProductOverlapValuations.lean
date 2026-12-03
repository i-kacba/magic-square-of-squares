import MagicSquareResearch.OffsetProductOverlap

/-! Prime valuations and the single direction in which a center prime can appear. -/

namespace MagicSquareCenter.OffsetProductOverlap

open PhaseRelations

theorem direction_ne_zero {m a b : ℤ} (distinct : (grid m a b).Injective2) (j : Fin 4) :
    directions a b j ≠ 0 := by
  intro zero
  fin_cases j
  · have eq : grid m a b 0 0 = grid m a b 1 1 := by simp_all [grid, directions]
    exact (by decide : (0 : Fin 3) ≠ 1) (distinct eq).1
  · have eq : grid m a b 0 2 = grid m a b 1 1 := by simp_all [grid, directions]
    exact (by decide : (0 : Fin 3) ≠ 1) (distinct eq).1
  · have eq : grid m a b 2 1 = grid m a b 1 1 := by simp [grid]; simp [directions] at zero; omega
    exact (by decide : (2 : Fin 3) ≠ 1) (distinct eq).1
  · have eq : grid m a b 1 2 = grid m a b 1 1 := by simp [grid]; simp [directions] at zero; omega
    exact (by decide : (2 : Fin 3) ≠ 1) (distinct eq).2

theorem denominator_exponent {e : ℕ} {a b : ℤ} (he : 0 < e)
    (distinct : (grid ((e : ℤ)^2) a b).Injective2) (p : ℕ) (j : Fin 4) :
    (offsetDens e a b j).factorization p =
      2 * e.factorization p - (directions a b j).natAbs.factorization p := by
  change (normalizedCorner e (directions a b j)).den.factorization p = _
  rw [corner_den he, Nat.factorization_div (Nat.gcd_dvd_left _ _), Finsupp.tsub_apply,
    Nat.factorization_gcd (pow_ne_zero 2 he.ne')
      (Int.natAbs_ne_zero.mpr (direction_ne_zero distinct j)), Finsupp.inf_apply,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  omega

theorem overlap_exponent {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) (p : ℕ) :
    let h := (offsetContent e a b).factorization p
    (denominatorOverlap (offsetDens e a b)).factorization p =
      min h (2 * e.factorization p - h) := by
  intro h
  have ep : 0 < e^2 := pow_pos he _
  have cd : offsetContent e a b ∣ e^2 := Nat.gcd_dvd_left _ _
  have cp : 0 < offsetContent e a b := Nat.gcd_pos_of_pos_left _ ep
  have qp : 0 < e^2 / offsetContent e a b := Nat.div_pos (Nat.le_of_dvd ep cd) cp
  rw [denominator_overlap_eq he prim sq, Nat.factorization_gcd cp.ne' qp.ne', Finsupp.inf_apply,
    Nat.factorization_div cd, Finsupp.tsub_apply, Nat.factorization_pow, Finsupp.smul_apply,
    smul_eq_mul]

/-- At each center prime there is at most one divisible offset. Its valuation
truncated at the center-square exponent is the valuation of the product content. -/
theorem content_direction {e p : ℕ} {a b : ℤ} (he : 0 < e) (hp : p.Prime) (pe : p ∣ e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    ∃ j : Fin 4,
      min (2 * e.factorization p) ((directions a b j).natAbs.factorization p) =
        (offsetContent e a b).factorization p ∧
      ∀ l, l ≠ j → (directions a b l).natAbs.factorization p = 0 := by
  have odd : p ≠ 2 := by
    rintro rfl
    have := Nat.odd_iff.mp (primitive_center_odd prim sq)
    omega
  have loc : ∃ j : Fin 4, ∀ l, l ≠ j → ¬ p ∣ (directions a b l).natAbs := by
    by_cases hit : ∃ j : Fin 4, p ∣ (directions a b j).natAbs
    · obtain ⟨j, hj⟩ := hit
      exact ⟨j, fun l ne hl => MagicSquares.Witness.no_two_directions hp odd ne
        (primitive_center_prime_not_dvd_both_offsets prim hp pe)
        ⟨Int.natCast_dvd.mpr hl, Int.natCast_dvd.mpr hj⟩⟩
    · exact ⟨0, fun l _ hl => hit ⟨l, hl⟩⟩
  obtain ⟨j, loc⟩ := loc
  have others (l) (ne : l ≠ j) := Nat.factorization_eq_zero_of_not_dvd (loc l ne)
  refine ⟨j, ?_, others⟩
  let G (i : Fin 4) := (e^2).gcd (directions a b i).natAbs
  have nz (i) : G i ≠ 0 := (Nat.gcd_pos_of_pos_left _ (pow_pos he 2)).ne'
  have fac (i) : (G i).factorization p =
      min (2 * e.factorization p) ((directions a b i).natAbs.factorization p) := by
    dsimp only [G]
    rw [Nat.factorization_gcd (pow_ne_zero 2 he.ne')
      (Int.natAbs_ne_zero.mpr (direction_ne_zero distinct i)), Finsupp.inf_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  rw [← fac, offset_content_eq_lcm prim sq]
  change (G j).factorization p = (((G 0).lcm (G 1)).lcm ((G 2).lcm (G 3))).factorization p
  rw [Nat.factorization_lcm (Nat.lcm_ne_zero (nz 0) (nz 1)) (Nat.lcm_ne_zero (nz 2) (nz 3)),
    Finsupp.sup_apply, Nat.factorization_lcm (nz 0) (nz 1), Nat.factorization_lcm (nz 2) (nz 3),
    Finsupp.sup_apply, Finsupp.sup_apply]
  have z (l) (ne : l ≠ j) : (G l).factorization p = 0 := by rw [fac, others l ne, min_zero]
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
  rcases cases with rfl | rfl | rfl | rfl <;> simp +decide [z]

/-- Below the center-square cap the selected direction has an exact valuation.
The same prime has full denominator exponent in the other three directions. -/
theorem exact_direction_of_partial_content {e p v : ℕ} {a b : ℤ} (he : 0 < e)
    (hp : p.Prime) (pe : p ∣ e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (content : (offsetContent e a b).factorization p = v) (below : v < 2 * e.factorization p) :
    ∃ j : Fin 4,
      (directions a b j).natAbs.factorization p = v ∧
      (offsetDens e a b j).factorization p = 2 * e.factorization p - v ∧
      ∀ l, l ≠ j → (directions a b l).natAbs.factorization p = 0 ∧
        (offsetDens e a b l).factorization p = 2 * e.factorization p := by
  obtain ⟨j, hj, others⟩ := content_direction he hp pe prim distinct sq
  have exactVal : (directions a b j).natAbs.factorization p = v := by
    rw [content] at hj
    omega
  refine ⟨j, exactVal, by rw [denominator_exponent he distinct, exactVal], fun l ne => ?_⟩
  exact ⟨others l ne, by rw [denominator_exponent he distinct, others l ne, Nat.sub_zero]⟩

#print axioms direction_ne_zero
#print axioms denominator_exponent
#print axioms overlap_exponent
#print axioms content_direction
#print axioms exact_direction_of_partial_content

end MagicSquareCenter.OffsetProductOverlap
