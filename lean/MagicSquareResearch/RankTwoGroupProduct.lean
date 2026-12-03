import MagicSquareResearch.EFECompositeAggregation
import MagicSquareResearch.TwoPrimeCenterEncoding

/-! Products of concrete Gaussian rows with independent prime depths. -/
namespace RankTwoGroup

open ThreePrimeResidual
open scoped BigOperators

noncomputable section

/-- The selected exponents of four actual Gaussian words. -/
structure Rows (ι : Type*) where
  base : ι → ℕ
  π : ι → G
  k : ι → ℕ
  idx : ι → Fin 4 → ℕ
  prime : ∀ i, (base i).Prime
  odd : ∀ i, base i % 2 = 1
  positive : ∀ i, 0 < k i
  norm : ∀ i, normZ (π i) = base i
  base_injective : Function.Injective base
  idx_le : ∀ i j, idx i j ≤ 2 * k i

namespace Rows

variable {ι : Type*} (R : Rows ι)

def row (i : ι) (j : Fin 4) : ℚ := ((R.idx i j : ℚ) - R.k i) / R.k i

def word (s : Finset ι) (j : Fin 4) : G :=
  ∏ i ∈ s, TwoPrimeCenter.block (R.π i) (R.k i) (R.idx i j)

/-- Conjugate precisely those generators whose normalized row is negated. -/
def oriented (w : Fin 4 → ℚ) (i : ι) : G := by
  classical
  exact if R.row i = w then R.π i else star (R.π i)

def generator (s : Finset ι) (w : Fin 4 → ℚ) : G :=
  ∏ i ∈ s, R.oriented w i ^ R.k i

private theorem norm_oriented (w : Fin 4 → ℚ) (i : ι) :
    normZ (R.oriented w i) = R.base i := by
  classical
  by_cases h : R.row i = w <;> simp [oriented, h, normZ_star, R.norm]

private theorem norm_prod (s : Finset ι) (f : ι → G) :
    normZ (∏ i ∈ s, f i) = ∏ i ∈ s, normZ (f i) := by
  let N : G →* ℤ := Zsqrtd.normMonoidHom
  have H := map_prod N f s
  change (∏ i ∈ s, f i).norm = ∏ i ∈ s, (f i).norm at H
  simpa only [normZ_eq] using H

theorem norm_generator (s : Finset ι) (w : Fin 4 → ℚ) :
    normZ (R.generator s w) = ((∏ i ∈ s, R.base i ^ R.k i : ℕ) : ℤ) := by
  rw [generator, norm_prod, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [normZ_pow, R.norm_oriented, Nat.cast_pow]

theorem norm_word (s : Finset ι) (w : Fin 4 → ℚ) (j : Fin 4) :
    normZ (R.word s j) = (normZ (R.generator s w))^2 := by
  rw [word, norm_prod, R.norm_generator, Nat.cast_prod, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [TwoPrimeCenter.block_norm (R.norm i) (R.k i) (R.idx_le i j), Nat.cast_pow, ← pow_mul]
  rw [Nat.mul_comm 2 (R.k i)]

private def primeRow (w : Fin 4 → ℚ) (i : ι) : EFEComposite.PrimeRow :=
  ⟨R.oriented w i, R.base i, R.k i, R.prime i, R.odd i, R.positive i, R.norm_oriented w i⟩

private theorem aggregate_eq (s : Finset ι) (w : Fin 4 → ℚ) :
    EFEComposite.aggregate (s.toList.map (R.primeRow w)) = R.generator s w := by
  rw [EFEComposite.aggregate, List.map_map, Finset.prod_map_toList]
  rfl

theorem primitive_generator (s : Finset ι) (w : Fin 4 → ℚ) :
    EFEComposite.Primitive (R.generator s w) := by
  rw [← R.aggregate_eq s w]
  apply EFEComposite.aggregate_primitive
  apply List.pairwise_map.mpr
  exact s.nodup_toList.imp (fun h eq => h (R.base_injective eq))

theorem odd_generator (s : Finset ι) (w : Fin 4 → ℚ) :
    Odd (normZ (R.generator s w)) := by
  rw [← R.aggregate_eq s w]
  exact EFEComposite.aggregate_odd _

theorem large_generator {s : Finset ι} (w : Fin 4 → ℚ) (hs : s.Nonempty) :
    1 < normZ (R.generator s w) := by
  rw [← R.aggregate_eq s w]
  apply EFEComposite.aggregate_norm_gt_one
  obtain ⟨i, hi⟩ := hs
  have H : R.primeRow w i ∈ s.toList.map (R.primeRow w) :=
    List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩
  intro empty
  simp [empty] at H

theorem coprime_generators {s t : Finset ι} (x y : Fin 4 → ℚ) (disjoint : Disjoint s t) :
    (normZ (R.generator s x)).natAbs.Coprime (normZ (R.generator t y)).natAbs := by
  rw [R.norm_generator, R.norm_generator, Int.natAbs_natCast, Int.natAbs_natCast]
  apply Nat.coprime_prod_left_iff.mpr
  intro i hi
  apply Nat.coprime_prod_right_iff.mpr
  intro j hj
  apply Nat.coprime_pow_primes _ _ (R.prime i) (R.prime j)
  intro eq
  have same := R.base_injective eq
  subst j
  exact Finset.disjoint_left.mp disjoint hi hj

private theorem row_eq_one_iff (i : ι) (j : Fin 4) :
    R.row i j = 1 ↔ R.idx i j = 2 * R.k i := by
  have hk : (R.k i : ℚ) ≠ 0 := by exact_mod_cast (R.positive i).ne'
  rw [row, div_eq_iff hk]
  constructor
  · intro h
    have E : (R.idx i j : ℚ) = 2 * (R.k i : ℚ) := by linarith only [h]
    exact_mod_cast E
  · intro h
    rw [h]
    push_cast
    ring

private theorem row_eq_neg_one_iff (i : ι) (j : Fin 4) :
    R.row i j = -1 ↔ R.idx i j = 0 := by
  have hk : (R.k i : ℚ) ≠ 0 := by exact_mod_cast (R.positive i).ne'
  rw [row, div_eq_iff hk]
  constructor
  · intro h
    have E : (R.idx i j : ℚ) = 0 := by linarith only [h]
    exact_mod_cast E
  · intro h
    simp [h]

theorem row_abs {w : Fin 4 → ℚ} {i : ι} (h : R.row i = w ∨ R.row i = -w) (j : Fin 4) :
    |R.row i j| = |w j| := by
  rcases h with h|h
  · rw [h]
  · rw [h]
    exact abs_neg _

private theorem factor_extreme {w : Fin 4 → ℚ} {i : ι} {j : Fin 4}
    (h : R.row i = w ∨ R.row i = -w) :
    (w j = 1 → TwoPrimeCenter.block (R.π i) (R.k i) (R.idx i j) = (R.oriented w i ^ R.k i)^2) ∧
    (w j = -1 → TwoPrimeCenter.block (R.π i) (R.k i) (R.idx i j) = star ((R.oriented w i ^ R.k i)^2)) := by
  classical
  have square (z : G) : (z ^ R.k i)^2 = z^(2*R.k i) := by
    rw [← pow_mul, Nat.mul_comm]
  by_cases same : R.row i = w
  · have eq := congrFun same j
    simp only [oriented, if_pos same, square]
    constructor
    · intro pos
      rw [(R.row_eq_one_iff i j).mp (eq.trans pos)]
      simp [TwoPrimeCenter.block]
    · intro neg
      rw [(R.row_eq_neg_one_iff i j).mp (eq.trans neg)]
      simp [TwoPrimeCenter.block, star_pow]
  · have eq := congrFun (h.resolve_left same) j
    change R.row i j = -(w j) at eq
    simp only [oriented, if_neg same, square]
    constructor
    · intro pos
      have sign : R.row i j = -1 := by rw [eq, pos]
      rw [(R.row_eq_neg_one_iff i j).mp sign]
      simp [TwoPrimeCenter.block]
    · intro neg
      have sign : R.row i j = 1 := by rw [eq, neg, neg_neg]
      rw [(R.row_eq_one_iff i j).mp sign]
      simp [TwoPrimeCenter.block, star_pow]

/-- Every extreme column aligns the whole group to one side of its generator. -/
theorem word_extreme {s : Finset ι} {w : Fin 4 → ℚ} {j : Fin 4}
    (aligned : ∀ i ∈ s, R.row i = w ∨ R.row i = -w) (hj : |w j| = 1) :
    R.word s j = R.generator s w ^ 2 ∨ R.word s j = star (R.generator s w ^ 2) := by
  rcases abs_eq (show (0:ℚ) ≤ 1 by decide) |>.mp hj with pos|neg
  · left
    rw [word, generator, ← Finset.prod_pow]
    exact Finset.prod_congr rfl (fun i hi => (R.factor_extreme (aligned i hi)).1 pos)
  · right
    rw [word, generator, ← Finset.prod_pow, star_prod]
    exact Finset.prod_congr rfl (fun i hi => (R.factor_extreme (aligned i hi)).2 neg)

/-- A rational prime in the generator's norm divides the actual omitted word. -/
theorem exceptional_dvd {s : Finset ι} {w : Fin 4 → ℚ} {j : Fin 4}
    (aligned : ∀ i ∈ s, R.row i = w ∨ R.row i = -w) (hj : |w j| < 1)
    (p : ℕ) (hp : p.Prime) (pd : p ∣ (normZ (R.generator s w)).natAbs) :
    (p : G) ∣ R.word s j := by
  rw [R.norm_generator, Int.natAbs_natCast] at pd
  obtain ⟨i, hi, pd⟩ := (hp.prime.dvd_finsetProd_iff (fun i => R.base i ^ R.k i)).mp pd
  have eq := Nat.prime_eq_prime_of_dvd_pow hp (R.prime i) pd
  rw [eq]
  have notRegular : ¬ TwoPrimeCenter.Regular (R.k i) (R.idx i j) := by
    have H : |R.row i j| < 1 := (R.row_abs (aligned i hi) j).trans_lt hj
    rintro (zero|top)
    · rw [(R.row_eq_neg_one_iff i j).mpr zero, abs_neg, abs_one] at H
      exact (lt_irrefl _ H)
    · rw [(R.row_eq_one_iff i j).mpr top, abs_one] at H
      exact (lt_irrefl _ H)
  exact (TwoPrimeCenter.block_exception (R.norm i) (R.idx_le i j) notRegular).trans
    (Finset.dvd_prod_of_mem _ hi)

end Rows

#print axioms Rows.primitive_generator
#print axioms Rows.coprime_generators
#print axioms Rows.word_extreme
#print axioms Rows.exceptional_dvd

end
end RankTwoGroup
