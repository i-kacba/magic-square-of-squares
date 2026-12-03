import MagicSquareResearch.OffsetProductOverlapValuations
import MagicSquareResearch.MixedPhaseDenominatorBinary
import MagicSquareResearch.ResidueBranches

/-! A squarefree edge denominator supported on primes 5 modulo 8 forces binary rows. -/

namespace MagicSquareCenter.EdgeBinaryDenominator

open PhaseRelations OffsetProductOverlap ThreePrimeResidual GaussianWords GlobalQuartet

private theorem prime_square_dvd_direction {e p : ℕ} {a b : ℤ} (hp : p.Prime) (pe : p ∣ e)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) (j : Fin 4)
    (pd : p ∣ (directions a b j).natAbs) : p^2 ∣ (directions a b j).natAbs := by
  have square : PositiveSquare ((e : ℤ)^2 + directions a b j) := by
    fin_cases j
    · simpa [grid, directions] using sq 0 0
    · simpa [grid, directions] using sq 0 2
    · simpa [grid, directions, add_assoc] using sq 2 1
    · simpa [grid, directions, sub_eq_add_neg, add_assoc] using sq 1 2
  obtain ⟨_, r, R⟩ := square
  have pe' : (p : ℤ) ∣ (e : ℤ) := by exact_mod_cast pe
  have pr : (p : ℤ) ∣ (r : ℤ) := by
    apply (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (n := 2)
    rw [← R]
    exact dvd_add (pe'.trans (dvd_pow_self _ (by decide : 2 ≠ 0))) (Int.natCast_dvd.mpr pd)
  have diff : directions a b j = (r : ℤ)^2 - (e : ℤ)^2 := by omega
  have div : (p : ℤ)^2 ∣ directions a b j := diff ▸
    dvd_sub (pow_dvd_pow_of_dvd pr 2) (pow_dvd_pow_of_dvd pe' 2)
  exact Int.natCast_dvd.mp (by exact_mod_cast div)

private theorem edge_den_dvd_center_sq {e : ℕ} {a b : ℤ} (he : 0 < e) (j : Fin 4) :
    offsetDens e a b j ∣ e^2 := by
  change (normalizedCorner e (directions a b j)).den ∣ e^2
  rw [corner_den he]
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

/-- A prime of the specified edge denominator is absent from that offset
and occurs exactly once in the primitive center root. -/
theorem depth_one_of_edge_denominator {e n p : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    {j : Fin 4} (edge : j = 2 ∨ j = 3) (den : offsetDens e a b j = n^2)
    (sf : Squarefree n) (hp : p.Prime) (pn : p ∣ n) (res : p % 8 = 5) :
    e.factorization p = 1 ∧ ¬ p ∣ (directions a b j).natAbs := by
  have pe : p ∣ e := hp.dvd_of_dvd_pow
    ((pn.trans (dvd_pow_self _ (by decide : 2 ≠ 0))).trans (den ▸ edge_den_dvd_center_sq he j))
  have no : ¬ p ∣ (directions a b j).natAbs := by
    intro pd
    have d := Int.natCast_dvd.mpr pd
    have mod8 := primitive_center_edge_prime_mod_eight hp pe prim sq (by
      rcases edge with rfl | rfl
      · exact Or.inl (by simpa [directions] using d)
      · exact Or.inr (by simpa [directions] using d))
    omega
  have D := denominator_exponent he distinct p j
  rw [den, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_one_of_squarefree sf hp pn, Nat.factorization_eq_zero_of_not_dvd no] at D
  exact ⟨by omega, no⟩

private theorem edge_saturation {e n p : ℕ} {a b : ℤ} (he : 0 < e)
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    {j : Fin 4} (den : offsetDens e a b j = n^2) (pn : ¬ p ∣ n) :
    2 * e.factorization p ≤ (directions a b j).natAbs.factorization p := by
  have D := denominator_exponent he distinct p j
  rw [den, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_eq_zero_of_not_dvd pn] at D
  omega

/-- Each complementary prime is fully absorbed by this edge, and has zero
offset valuation in the other three physical directions. -/
theorem complementary_prime_at_edge {e n p : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    {j : Fin 4} (den : offsetDens e a b j = n^2) (hp : p.Prime) (pe : p ∣ e) (pn : ¬ p ∣ n) :
    p^(2 * e.factorization p) ∣ (directions a b j).natAbs ∧
      (offsetContent e a b).factorization p = 2 * e.factorization p ∧
      ∀ l, l ≠ j → (directions a b l).natAbs.factorization p = 0 := by
  have sat := edge_saturation he distinct den pn
  have pos := hp.factorization_pos_of_dvd he.ne' pe
  obtain ⟨l, hv, other⟩ := content_direction he hp pe prim distinct sq
  have same : j = l := by
    by_contra ne
    rw [other j ne] at sat
    omega
  subst l
  exact ⟨(hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr (direction_ne_zero distinct j))).mpr sat,
    hv.symm.trans (Nat.min_eq_left sat), other⟩

/-- The arithmetic overlap is one on a primitive board with such an edge. -/
theorem overlap_one_of_edge {e n : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    {j : Fin 4} (edge : j = 2 ∨ j = 3) (den : offsetDens e a b j = n^2)
    (sf : Squarefree n) (mod8 : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 5) :
    denominatorOverlap (offsetDens e a b) = 1 := by
  let C := denominatorOverlap (offsetDens e a b)
  have Cpos : 0 < C := Nat.gcd_pos_of_pos_left _
    (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_left _ (Rat.den_pos _)))
  by_contra bad
  let p := C.minFac
  have hp : p.Prime := Nat.minFac_prime bad
  have pC : p ∣ C := Nat.minFac_dvd C
  have pe : p ∣ e := hp.dvd_of_dvd_pow (pC.trans (overlap_dvd_center_sq he prim))
  have nz := hp.factorization_pos_of_dvd Cpos.ne' pC
  have E := overlap_exponent he prim sq p
  change C.factorization p =
    min ((offsetContent e a b).factorization p) (2 * e.factorization p - (offsetContent e a b).factorization p) at E
  by_cases pn : p ∣ n
  · have one := (depth_one_of_edge_denominator he prim distinct sq edge den sf hp pn (mod8 p hp pn)).1
    obtain ⟨l, hv, _⟩ := content_direction he hp pe prim distinct sq
    rw [← hv, one] at E
    by_cases pd : p ∣ (directions a b l).natAbs
    · have full := (hp.pow_dvd_iff_le_factorization
        (Int.natAbs_ne_zero.mpr (direction_ne_zero distinct l))).mp (prime_square_dvd_direction hp pe sq l pd)
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd pd] at E
      omega
  · have full := (complementary_prime_at_edge he prim distinct sq den hp pe pn).2.1
    rw [full] at E
    omega

/-- Every fitted matrix is binary and has rank four at this primitive center. -/
theorem binary_rank_of_edge {e n : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    {j : Fin 4} (edge : j = 2 ∨ j = 3) (den : offsetDens e a b j = n^2)
    (sf : Squarefree n) (mod8 : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 5)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i : ℕ)) (bound : ∀ i l, idx i l ≤ 2 * e.factorization i)
    (fit : ∀ l, |offset (columnWords π (fun i => e.factorization i) idx l)| = |directions a b l|) :
    BinaryDepthPhase.BinaryIndices e idx ∧ (valuationMatrix e idx).rank = 4 := by
  have binary := (binary_iff_denominator_overlap_one he prim sq π idx norm bound fit).mpr
    (overlap_one_of_edge he prim distinct sq edge den sf mod8)
  exact ⟨binary, rank_four_of_binary_indices he prim distinct sq π idx norm bound fit binary⟩

/-- The complementary prime is balanced on the edge and extremal elsewhere. -/
theorem complementary_indices_at_edge {e n : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    {j : Fin 4} (den : offsetDens e a b j = n^2)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i : ℕ)) (bound : ∀ i l, idx i l ≤ 2 * e.factorization i)
    (fit : ∀ l, |offset (columnWords π (fun i => e.factorization i) idx l)| = |directions a b l|)
    (i : e.primeFactors) (pn : ¬ (i : ℕ) ∣ n) :
    idx i j = e.factorization i ∧
      ∀ l, l ≠ j → idx i l = 0 ∨ idx i l = 2 * e.factorization i := by
  obtain ⟨hp, pe, _⟩ := Nat.mem_primeFactors.mp i.property
  have others := (complementary_prime_at_edge he prim distinct sq den hp pe pn).2.2
  have D (l) : (offsetDens e a b l).factorization i = 2 * ((idx i l : ℤ) - e.factorization i).natAbs :=
    (OffsetDenominator.physical_offset_valuations he prim sq π idx norm bound fit i l).1
  have zero := D j
  rw [den, Nat.factorization_eq_zero_of_not_dvd (fun hd => pn (hp.dvd_of_dvd_pow hd))] at zero
  refine ⟨by omega, fun l ne => ?_⟩
  have full := denominator_exponent he distinct (i : ℕ) l
  rw [D, others l ne] at full
  have b := bound i l
  omega

theorem primitive_support_of_edge {e n : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    {j : Fin 4} (edge : j = 2 ∨ j = 3) (den : offsetDens e a b j = n^2)
    (sf : Squarefree n) (mod8 : ∀ p : ℕ, p.Prime → p ∣ n → p % 8 = 5) :
    4 ≤ e.primeFactors.card := by
  obtain ⟨π, idx, norm, bound, fit⟩ := physical_words he prim sq
  have rank := (binary_rank_of_edge he prim distinct sq edge den sf mod8 π idx norm bound fit).2
  have le := (valuationMatrix e idx).rank_le_card_height
  rwa [rank, Fintype.card_coe] at le

#print axioms depth_one_of_edge_denominator
#print axioms complementary_prime_at_edge
#print axioms overlap_one_of_edge
#print axioms binary_rank_of_edge
#print axioms complementary_indices_at_edge
#print axioms primitive_support_of_edge

end MagicSquareCenter.EdgeBinaryDenominator
