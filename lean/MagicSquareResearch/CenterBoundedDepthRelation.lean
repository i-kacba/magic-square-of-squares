import MagicSquareResearch.CenterBoundedDepthRelationCofactor
import MagicSquareResearch.CenterRankThree
import Mathlib.Data.Nat.Squarefree

/-! Bounded integer kernel vectors for actual Gaussian exponent rows. -/
namespace MagicSquareCenter.GaussianWords

open ThreePrimeResidual MagicSquares.Witness CenterBoundedDepthRelation
open scoped BigOperators

/-- The normalized rational matrix used by `CenterRankThree`. -/
abbrev valuationMatrix (e : ℕ) (idx : e.primeFactors → Fin 4 → ℕ) :
    Matrix e.primeFactors (Fin 4) ℚ :=
  Matrix.of (fun i j => weight (e.factorization i) (idx i j))

/-- The same rows after clearing the denominator at each prime. -/
def clearedWeight (e : ℕ) (idx : e.primeFactors → Fin 4 → ℕ)
    (i : e.primeFactors) (j : Fin 4) : ℤ :=
  (idx i j : ℤ) - e.factorization i

/-- Actual prime-indexed rows and their signed integral minors certify the
whole kernel relation. The rank upper bound selects the rank-three branch. -/
theorem physical_cofactor_certificate {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i:ℕ)) (bound : ∀ i j, idx i j ≤ 2 * e.factorization i)
    (fit : ∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))| =
      |directions a b j|)
    (rank_le : (valuationMatrix e idx).rank ≤ 3) :
    ∃ (pick : Fin 3 → e.primeFactors) (c : Fin 4 → ℤ),
      LinearIndependent ℚ (fun i => (valuationMatrix e idx).row (pick i)) ∧
      c = cofactors (Matrix.of (fun i => clearedWeight e idx (pick i))) ∧ c ≠ 0 ∧
      (fun j => (c j : ℚ)) ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin ∧
      (∀ i, (∑ j, clearedWeight e idx i j * c j) = 0) ∧
      ∀ j, |c j| ≤ (4 * ∏ i : Fin 3, e.factorization (pick i) : ℕ) := by
  have rank : (valuationMatrix e idx).rank = 3 :=
    le_antisymm rank_le (rank_of_physical_words he prim distinct sq π idx norm bound fit)
  have positive (i : e.primeFactors) : 0 < e.factorization i := by
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp i.property
    exact hp.factorization_pos_of_dvd he.ne' hd
  refine rank_three_integer_relation (valuationMatrix e idx).row (clearedWeight e idx)
    (fun i => e.factorization i) rank positive (fun i => (row_extremal he prim sq π idx norm bound fit i).1) ?_
  intro i j
  change ((clearedWeight e idx i j : ℤ) : ℚ) = (e.factorization i : ℚ) *
      weight (e.factorization i) (idx i j)
  simp only [clearedWeight, Int.cast_sub, Int.cast_natCast, weight]
  rw [mul_comm, div_mul_cancel₀ _ (by exact_mod_cast (positive i).ne')]

/-- At depth at most `K`, a rank-three physical matrix has a nonzero
integer kernel vector with all four coefficients at most `4 * K^3` in magnitude. -/
theorem physical_kernel_bounded {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i:ℕ)) (bound : ∀ i j, idx i j ≤ 2 * e.factorization i)
    (fit : ∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))| =
      |directions a b j|)
    (rank_le : (valuationMatrix e idx).rank ≤ 3) {K : ℕ}
    (depth : ∀ i : e.primeFactors, e.factorization i ≤ K) :
    ∃ c : Fin 4 → ℤ, c ≠ 0 ∧
      (fun j => (c j : ℚ)) ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin ∧
      (∀ i, (∑ j, clearedWeight e idx i j * c j) = 0) ∧
      ∀ j, |c j| ≤ (4 * K^3 : ℕ) := by
  obtain ⟨pick, c, _, _, ne, kernel, integer, height⟩ :=
    physical_cofactor_certificate he prim distinct sq π idx norm bound fit rank_le
  have prod : (∏ i : Fin 3, e.factorization (pick i)) ≤ K^3 := by
    calc
      _ ≤ ∏ _ : Fin 3, K := Finset.prod_le_prod' (fun i _ => depth (pick i))
      _ = _ := by simp
  exact ⟨c, ne, kernel, integer, fun j => (height j).trans (by
    exact_mod_cast Nat.mul_le_mul_left 4 prod)⟩

/-- For a squarefree center, the coefficient bound is four regardless
of the number of prime factors. -/
theorem physical_kernel_squarefree {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i:ℕ)) (bound : ∀ i j, idx i j ≤ 2 * e.factorization i)
    (fit : ∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))| =
      |directions a b j|)
    (rank_le : (valuationMatrix e idx).rank ≤ 3) (squarefree : Squarefree e) :
    ∃ c : Fin 4 → ℤ, c ≠ 0 ∧
      (fun j => (c j : ℚ)) ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin ∧
      (∀ i, (∑ j, clearedWeight e idx i j * c j) = 0) ∧ ∀ j, |c j| ≤ 4 := by
  simpa using physical_kernel_bounded he prim distinct sq π idx norm bound fit rank_le
    (K := 1) (fun i => squarefree.natFactorization_le_one i)

#print axioms physical_cofactor_certificate
#print axioms physical_kernel_bounded
#print axioms physical_kernel_squarefree

end MagicSquareCenter.GaussianWords
