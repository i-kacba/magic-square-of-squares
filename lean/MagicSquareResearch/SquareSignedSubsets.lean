import MagicSquareResearch.SquareSignedSubsetsCore
import MagicSquareResearch.CornerEdgeMatrix

/-! Signed characters on arbitrary boards, Gaussian words, and valuation kernels. -/
namespace SquareSignedSubsets

open MagicSquareCenter ThreePrimeResidual GlobalQuartet
open scoped BigOperators

/-- The signed character exclusion in the coordinates of an arbitrary board. -/
theorem full_grid_signed_product_excluded {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (distinct : g.Injective2)
    (square : ∀ i j, PositiveSquare (g i j))
    {z : Fin 4 → ℂˣ} (p : ∀ j, Projects (z j)
      ((directions (g 0 0-g 1 1) (g 0 2-g 1 1) j:ℚ)/(g 1 1:ℚ)))
    (n : Fin 4 → ℤ) (small : ∀ j, |n j| ≤ 1) (nonzero : n ≠ 0) :
    (∏ j, z j ^ n j) ≠ 1 ∧ (∏ j, z j ^ n j) ≠ -1 := by
  obtain ⟨_,form⟩ := (lines_iff _ _).mp lines
  obtain ⟨_,e,center⟩ := square 1 1
  let a := g 0 0-g 1 1
  let b := g 0 2-g 1 1
  have H : g = grid ((e:ℤ)^2) a b := by
    change g = grid (g 1 1) a b at form
    rw [← center]
    exact form
  have proj (j : Fin 4) : Projects (z j) ((directions a b j:ℚ)/(e:ℚ)^2) := by
    have P := p j
    change Projects (z j) ((directions a b j:ℚ)/(g 1 1:ℚ)) at P
    rwa [center, Int.cast_pow, Int.cast_natCast] at P
  exact grid_signed_product_excluded (H ▸ distinct) (H ▸ square) proj n small nonzero

private theorem projects_neg_offset {z : ℂˣ} {a : ℚ} (p : Projects z a) : Projects z (-a) := by
  obtain ⟨x, hx, h⟩ := p
  have E : phase (-x) (-a) = -phase x a := by simp [phase]; ring
  exact ⟨-x, by simpa using hx, by simpa [E, or_comm] using h⟩

private theorem word_nonzero {e : ℕ} (he : 0 < e) {w : GaussianInt}
    (norm : w.norm.natAbs = e^2) : w ≠ 0 := by
  intro H
  exact (pow_ne_zero 2 he.ne') (by simpa [H] using norm.symm)

private theorem word_projects {e : ℕ} (he : 0 < e) {w : GaussianInt} {d : ℤ}
    (norm : w.norm.natAbs = e^2) (fit : |offset w| = |d|) :
    Projects (Units.mk0 (gaussPhase w) (gaussPhase_ne_zero (word_nonzero he norm)))
      ((d:ℚ)/(e:ℚ)^2) := by
  have O : (w*w).im = offset w := by simp [offset,pow_two]
  have P := integer_phase_projects he norm O
  rcases abs_eq_abs.mp fit with H | H
  · simpa only [H] using P
  · simpa only [H, Int.cast_neg, neg_div, neg_neg] using projects_neg_offset P

/-- The Gaussian phase product is excluded for every matching choice of words. -/
theorem grid_word_signed_product_excluded {e : ℕ} {a b : ℤ} (he : 0 < e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (square : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (w : Fin 4 → GaussianInt) (norm : ∀ j, (w j).norm.natAbs = e^2)
    (fit : ∀ j, |offset (w j)| = |directions a b j|)
    (n : Fin 4 → ℤ) (small : ∀ j, |n j| ≤ 1) (nonzero : n ≠ 0) :
    (∏ j, gaussPhase (w j) ^ n j) ≠ 1 ∧ (∏ j, gaussPhase (w j) ^ n j) ≠ -1 := by
  let z (j : Fin 4) : ℂˣ :=
    Units.mk0 _ (gaussPhase_ne_zero (word_nonzero he (norm j)))
  have P (j : Fin 4) : Projects (z j) ((directions a b j:ℚ)/(e:ℚ)^2) :=
    word_projects he (norm j) (fit j)
  obtain ⟨pos,neg⟩ := grid_signed_product_excluded distinct square P n small nonzero
  let v : ℂˣ := ∏ j, z j ^ n j
  have E : (v:ℂ) = ∏ j, gaussPhase (w j) ^ n j := by simp [v,z,Units.coe_prod]
  rw [← E]
  exact ⟨fun h => pos (Units.ext h), fun h => neg (Units.ext h)⟩

private def subsetExponents (S T : Finset (Fin 4)) (j : Fin 4) : ℤ :=
  (if j ∈ S then 1 else 0) - (if j ∈ T then 1 else 0)

private theorem subset_quotient (z : Fin 4 → ℂˣ) (S T : Finset (Fin 4)) :
    (∏ j, z j ^ subsetExponents S T j) = (∏ j ∈ S, z j) / (∏ j ∈ T, z j) := by
  have factor (U : Finset (Fin 4)) :
      (∏ j, z j ^ (if j ∈ U then (1:ℤ) else 0)) = ∏ j ∈ U, z j := by
    calc
      _ = ∏ j, if j ∈ U then z j else 1 := by
        apply Finset.prod_congr rfl
        intro j _
        by_cases h : j ∈ U <;> simp [h]
      _ = _ := by rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  simp only [subsetExponents, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, factor]

private theorem subset_products_of_characters {z : Fin 4 → ℂˣ}
    (exclude : ∀ n : Fin 4 → ℤ, (∀ j, |n j| ≤ 1) → n ≠ 0 →
      (∏ j, z j ^ n j) ≠ 1 ∧ (∏ j, z j ^ n j) ≠ -1)
    {S T : Finset (Fin 4)} (different : S ≠ T) :
    (∏ j ∈ S, z j) ≠ (∏ j ∈ T, z j) ∧ (∏ j ∈ S, z j) ≠ -(∏ j ∈ T, z j) := by
  have nz : subsetExponents S T ≠ 0 := by
    intro eq
    apply different
    ext j
    have H := congrFun eq j
    by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> simp [subsetExponents,hS,hT] at H ⊢
  have small (j : Fin 4) : |subsetExponents S T j| ≤ 1 := by
    by_cases hS : j ∈ S <;> by_cases hT : j ∈ T <;> norm_num [subsetExponents,hS,hT]
  obtain ⟨pos,neg⟩ := exclude _ small nz
  rw [subset_quotient] at pos neg
  exact ⟨fun h => pos (by simp [h]), fun h => neg (by simp [h, div_eq_mul_inv, neg_mul])⟩

/-- All sixteen subset products are pairwise distinct modulo phase signs. -/
theorem full_grid_subset_products_excluded {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (distinct : g.Injective2)
    (square : ∀ i j, PositiveSquare (g i j))
    {z : Fin 4 → ℂˣ} (p : ∀ j, Projects (z j)
      ((directions (g 0 0-g 1 1) (g 0 2-g 1 1) j:ℚ)/(g 1 1:ℚ)))
    {S T : Finset (Fin 4)} (different : S ≠ T) :
    (∏ j ∈ S, z j) ≠ (∏ j ∈ T, z j) ∧ (∏ j ∈ S, z j) ≠ -(∏ j ∈ T, z j) :=
  subset_products_of_characters (full_grid_signed_product_excluded lines distinct square p) different

theorem grid_subset_products_excluded {e : ℕ} {a b : ℤ}
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (square : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    {z : Fin 4 → ℂˣ} (p : ∀ j, Projects (z j) ((directions a b j:ℚ)/(e:ℚ)^2))
    {S T : Finset (Fin 4)} (different : S ≠ T) :
    (∏ j ∈ S, z j) ≠ (∏ j ∈ T, z j) ∧ (∏ j ∈ S, z j) ≠ -(∏ j ∈ T, z j) :=
  subset_products_of_characters (grid_signed_product_excluded distinct square p) different

/-- Pairwise separation for the subset products of actual Gaussian phases. -/
theorem grid_word_subset_products_excluded {e : ℕ} {a b : ℤ} (he : 0 < e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (square : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (w : Fin 4 → GaussianInt) (norm : ∀ j, (w j).norm.natAbs = e^2)
    (fit : ∀ j, |offset (w j)| = |directions a b j|)
    {S T : Finset (Fin 4)} (different : S ≠ T) :
    (∏ j ∈ S, gaussPhase (w j)) ≠ (∏ j ∈ T, gaussPhase (w j)) ∧
    (∏ j ∈ S, gaussPhase (w j)) ≠ -(∏ j ∈ T, gaussPhase (w j)) := by
  let z (j : Fin 4) : ℂˣ :=
    Units.mk0 _ (gaussPhase_ne_zero (word_nonzero he (norm j)))
  have P (j : Fin 4) : Projects (z j) ((directions a b j:ℚ)/(e:ℚ)^2) :=
    word_projects he (norm j) (fit j)
  obtain ⟨pos,neg⟩ := grid_subset_products_excluded distinct square P different
  constructor <;> intro H
  · exact pos (Units.ext (by simpa [z,Units.coe_prod] using H))
  · exact neg (Units.ext (by simpa [z,Units.coe_prod] using H))

#print axioms full_grid_signed_product_excluded
#print axioms grid_word_signed_product_excluded
#print axioms full_grid_subset_products_excluded
#print axioms grid_subset_products_excluded
#print axioms grid_word_subset_products_excluded

end SquareSignedSubsets

namespace MagicSquareCenter.PhaseRelations

open ThreePrimeResidual GlobalQuartet SquareSignedSubsets
open MagicSquareCenter.GaussianWords (weight)

/-- A signed vector of support at least one never lies in the actual valuation kernel. -/
theorem signed_exponents_not_in_kernel {e : ℕ} {a b : ℤ} (he : 0 < e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (square : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (N : ∀ i, normZ (π i) = (i:ℕ)) (bound : ∀ i j, idx i j ≤ 2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j|)
    (n : Fin 4 → ℤ) (small : ∀ j, |n j| ≤ 1) (nonzero : n ≠ 0) :
    (fun j => (n j:ℚ)) ∉ LinearMap.ker
      (Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).mulVecLin := by
  intro mem
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  have pos (i : e.primeFactors) : 0 < e.factorization i :=
    (hp i).1.factorization_pos_of_dvd he.ne' (hp i).2.1
  have nz (i : e.primeFactors) : π i ≠ 0 := by
    intro z
    have Q := N i
    rw [z,show normZ (0:G)=0 by decide] at Q
    exact (hp i).1.ne_zero (by exact_mod_cast Q.symm)
  exact (grid_word_signed_product_excluded he distinct square _
    (columnWords_norm he π idx N bound) fit n small nonzero).1
    (character_one_of_mem_ker π nz _ pos idx bound n mem)

#print axioms signed_exponents_not_in_kernel

end MagicSquareCenter.PhaseRelations
