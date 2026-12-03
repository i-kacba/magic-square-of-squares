import MagicSquareResearch.AllDepthTripleLightTypes

/-! If there are no zero-light rows, every half-heavy tag must occur. -/
namespace MagicSquareCenter.AllDepthTripleLight

open ThreePrimeResidual GaussianWords GlobalQuartet PhaseRelations

private theorem other_columns : ∀ (o heavy : Fin 4), o ≠ heavy →
    ∃ u v : Fin 4, u ≠ v ∧ u ≠ heavy ∧ v ≠ heavy ∧
      ∀ t : Fin 4, t ≠ o → t ≠ heavy → t = u ∨ t = v := by
  decide +kernel

/-- If every row has its half weight at the heavy column, all three choices
of minority light column occur. Otherwise the two retained light
columns have equal absolute exponent columns with fixed relative sign. -/
theorem all_half_three_tags {e : ℕ} {a b : ℤ} (he : 0 < e)
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (bound : ∀ i j, idx i j ≤ 2 * e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j|)
    (heavy : Fin 4) (sg : Fin 4 → Bool) (tag : e.primeFactors → Fin 4) (r : e.primeFactors → Bool)
    (light : ∀ i, tag i ≠ heavy)
    (row : ∀ i j, (signInt (r i) : ℚ) * (signInt (columnSign heavy sg j) : ℚ) *
      weight (e.factorization i) (idx i j) = pattern heavy (tag i) true j) :
    ∀ o, o ≠ heavy → ∃ i, tag i = o := by
  intro o h
  by_contra missing
  obtain ⟨u, v, ne, hu, hv, cover⟩ := other_columns o heavy h
  let c := columnSign heavy sg
  let w (i : e.primeFactors) (j : Fin 4) := weight (e.factorization i) (idx i j)
  have relation (i : e.primeFactors) :
      (signInt (r i) : ℚ) * (signInt (c u) : ℚ) * w i u =
        -((signInt (r i) : ℚ) * (signInt (c v) : ℚ) * w i v) := by
    change (signInt (r i) : ℚ) * (signInt (columnSign heavy sg u) : ℚ) *
      weight (e.factorization i) (idx i u) =
      -((signInt (r i) : ℚ) * (signInt (columnSign heavy sg v) : ℚ) *
        weight (e.factorization i) (idx i v))
    rw [row i u, row i v]
    rcases cover (tag i) (fun key => missing ⟨i, key⟩) (light i) with U | V
    · norm_num [pattern, U, hu, hv, ne.symm]
    · norm_num [pattern, V, hu, hv, ne]
  apply columns_separated π (fun i => e.factorization i) (BinaryDepthPhase.depth_pos he)
    idx bound distinct fit ne
  by_cases same : c u = c v
  · right
    intro i
    change w i u = -w i v
    have E := relation i
    rw [same] at E
    cases R : r i <;> cases C : c v <;> norm_num [R, C, signInt] at E <;> linarith
  · left
    intro i
    change w i u = w i v
    have opp : c u = !(c v) := by
      cases U : c u <;> cases V : c v <;>
        first | rfl | exact False.elim (same (U.trans V.symm))
    have E := relation i
    rw [opp] at E
    cases R : r i <;> cases C : c v <;> norm_num [R, C, signInt] at E <;> linarith

#print axioms all_half_three_tags

end MagicSquareCenter.AllDepthTripleLight
