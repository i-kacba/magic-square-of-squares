import MagicSquareResearch.AllDepthTripleLightRows
import MagicSquareResearch.OneInteriorPhaseOrthant

/-! A physical 1112 configuration requires two different half-heavy types. -/
namespace MagicSquareCenter.AllDepthTripleLight

open ThreePrimeResidual GaussianWords GlobalQuartet PhaseRelations

private theorem zero_light_nonnegative (heavy tag j : Fin 4) :
    0 ≤ pattern heavy tag false j := by
  unfold pattern
  split
  · norm_num
  · split <;> norm_num

private theorem half_heavy_positive (heavy tag j : Fin 4) (ne : j ≠ tag) :
    0 < pattern heavy tag true j := by
  by_cases h : j = heavy <;> norm_num [pattern, h, ne]

/-- Omitting the common minority light column would make the other three
columns coherent, with every half-heavy row strict on all three.
Thus the half-heavy rows must have at least two different minority tags. -/
theorem two_half_tags {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i : ℕ)) (bound : ∀ i j, idx i j ≤ 2 * e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j|)
    (heavy : Fin 4) (sg : Fin 4 → Bool)
    (tag : e.primeFactors → Fin 4) (half r : e.primeFactors → Bool)
    (row : ∀ i j, (signInt (r i) : ℚ) * (signInt (columnSign heavy sg j) : ℚ) *
      weight (e.factorization i) (idx i j) = pattern heavy (tag i) (half i) j) :
    ∃ p q, half p = true ∧ half q = true ∧ tag p ≠ tag q := by
  classical
  by_contra missing
  by_cases hit : ∃ i, half i = true
  · obtain ⟨p, hp⟩ := hit
    have same (i) (hi : half i = true) : tag i = tag p := by
      by_contra ne
      exact missing ⟨i, p, hi, hp, ne⟩
    apply OneInteriorPhase.strict_orthant_triple_excluded he prim distinct sq π idx norm bound fit
      p (tag p) r (columnSign heavy sg)
    · intro i j ne
      rw [row]
      cases hi : half i
      · exact zero_light_nonnegative heavy (tag i) j
      · rw [same i hi]
        exact (half_heavy_positive heavy (tag p) j ne).le
    · intro j ne
      rw [row, hp]
      exact half_heavy_positive heavy (tag p) j ne
  · apply SquareOrthant.physical_not_coherent he prim distinct sq π idx norm bound fit
    refine ⟨r, columnSign heavy sg, fun i j => ?_⟩
    rw [row]
    cases hi : half i
    · exact zero_light_nonnegative heavy (tag i) j
    · exact (hit ⟨i, hi⟩).elim

/-- Two distinct split primes of even depth are necessary. In addition
the two primes can be chosen from different minority-light types. -/
theorem physical_two_even_primes {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i : ℕ)) (bound : ∀ i j, idx i j ≤ 2 * e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j|)
    (heavy : Fin 4) (sg : Fin 4 → Bool)
    (K : (fun j => (coefficient heavy sg j : ℚ)) ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin) :
    ∃ p q : e.primeFactors, p ≠ q ∧ (2 ∣ e.factorization p) ∧ (2 ∣ e.factorization q) := by
  obtain ⟨tag, half, r, _, row, depth⟩ := physical_rows he prim sq π idx norm bound fit heavy sg K
  obtain ⟨p, q, hp, hq, ne⟩ :=
    two_half_tags he prim distinct sq π idx norm bound fit heavy sg tag half r row
  obtain ⟨u, _, hu, _⟩ := depth p hp
  obtain ⟨v, _, hv, _⟩ := depth q hq
  exact ⟨p, q, fun eq => ne (congrArg tag eq), ⟨u, hu⟩, ⟨v, hv⟩⟩

#print axioms two_half_tags
#print axioms physical_two_even_primes

end MagicSquareCenter.AllDepthTripleLight
