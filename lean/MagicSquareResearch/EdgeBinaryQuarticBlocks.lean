import MagicSquareResearch.EdgeBinaryDenominatorScales

/-! Coprime blocks of the three retained endpoint signs on a 24/25 edge. -/

namespace MagicSquareCenter.EdgeBinaryQuartic

open PhaseRelations GaussianWords GlobalQuartet ThreePrimeResidual

/-- Two comparisons to the first corner label a triple up to simultaneous conjugation. -/
def signClass (cornerA cornerB otherEdge : Bool) : Bool × Bool :=
  (decide (cornerA = cornerB), decide (cornerA = otherEdge))

theorem signClass_flip (a b c : Bool) :
    signClass (!a) (!b) (!c) = signClass a b c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem signClass_eq_iff (a b c u v w : Bool) :
    signClass a b c = signClass u v w ↔
      (a = u ∧ b = v ∧ c = w) ∨ (a = !u ∧ b = !v ∧ c = !w) := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> decide

def signBlock {f : ℕ} (label : f.primeFactors → Bool × Bool) (t : Bool × Bool) : ℕ :=
  ∏ i ∈ Finset.univ.filter (fun i => label i = t), (i : ℕ)^f.factorization i

theorem sign_block_product {f : ℕ} (hf : 0 < f) (label : f.primeFactors → Bool × Bool) :
    (∏ t, signBlock label t) = f := by
  rw [show (∏ t, signBlock label t) = ∏ i : f.primeFactors, (i : ℕ)^f.factorization i
    from Finset.prod_fiberwise ..]
  exact (Nat.prod_primeFactors_coe_pow_factorization hf.ne').symm

theorem prime_dvd_sign_block {f : ℕ} {p : ℕ} (hf : 0 < f) (hp : p.Prime)
    (label : f.primeFactors → Bool × Bool) (t : Bool × Bool) :
    p ∣ signBlock label t ↔ ∃ i : f.primeFactors, (i : ℕ) = p ∧ label i = t := by
  rw [signBlock, hp.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨i, mem, div⟩
    exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hp (Nat.mem_primeFactors.mp i.property).1).mp
      (hp.dvd_of_dvd_pow div)).symm, (Finset.mem_filter.mp mem).2⟩
  · rintro ⟨i, rfl, tag⟩
    have dep := (Nat.mem_primeFactors.mp i.property).1.factorization_pos_of_dvd hf.ne'
      (Nat.mem_primeFactors.mp i.property).2.1
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, tag⟩, dvd_pow_self _ dep.ne'⟩

theorem sign_blocks_pairwise {f : ℕ} (hf : 0 < f) (label : f.primeFactors → Bool × Bool) :
    Pairwise fun t s => (signBlock label t).Coprime (signBlock label s) := by
  intro t s ne
  apply Nat.coprime_of_dvd'
  intro p hp P Q
  obtain ⟨i, I, it⟩ := (prime_dvd_sign_block hf hp label t).mp P
  obtain ⟨l, L, ls⟩ := (prime_dvd_sign_block hf hp label s).mp Q
  obtain rfl : i = l := Subtype.val_injective (I.trans L.symm)
  exact (ne (it.symm.trans ls)).elim

/-- Regard a prime of the cofactor as a prime of the original center. -/
def liftPrime {e f : ℕ} (he : 0 < e) (hf : f ∣ e)
    (i : f.primeFactors) : e.primeFactors :=
  ⟨i, by
    obtain ⟨hp, pd, _⟩ := Nat.mem_primeFactors.mp i.property
    exact Nat.mem_primeFactors.mpr ⟨hp, pd.trans hf, he.ne'⟩⟩

def endpointClass {e f : ℕ} (he : 0 < e) (hf : f ∣ e)
    (idx : e.primeFactors → Fin 4 → ℕ) (o : Fin 4) (i : f.primeFactors) : Bool × Bool :=
  signClass (decide (idx (liftPrime he hf i) 0 = 0))
    (decide (idx (liftPrime he hf i) 1 = 0)) (decide (idx (liftPrime he hf i) o = 0))

/-- The factorization and coprime partition keep the actual four input
words and their units. The distinguished edge is the sum direction. -/
theorem original_word_sign_blocks {f : ℕ} {a b : ℤ} (hf : 0 < f) (no5 : ¬ 5 ∣ f)
    (prim : Primitive (grid (((5*f : ℕ) : ℤ)^2) a b))
    (distinct : (grid (((5*f : ℕ) : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid (((5*f : ℕ) : ℤ)^2) a b i j))
    (fixed : |normalizedCorner (5*f) (a+b)| = 24/25)
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs = (5*f)^2)
    (fit : ∀ j, |offset (w j)| = |directions a b j|) :
    let e := 5*f
    let he : 0 < e := Nat.mul_pos (by decide) hf
    let fe : f ∣ e := dvd_mul_left _ _
    ∃ (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ) (u : Fin 4 → G),
      (∀ i, normZ (π i) = (i : ℕ)) ∧ (∀ i j, idx i j ≤ 2*e.factorization i) ∧
      (∀ j, (u j).norm.natAbs = 1 ∧ w j = u j * columnWords π (fun i => e.factorization i) idx j) ∧
      (∀ i : f.primeFactors, let p := liftPrime he fe i
        idx p 2 = e.factorization p ∧
        ∀ j, j ≠ 2 → idx p j = 0 ∨ idx p j = 2*e.factorization p) ∧
      let F := signBlock (endpointClass he fe idx 3)
      (∏ t, F t) = f ∧ Pairwise (fun i j => (F i).Coprime (F j)) := by
  intro e he fe
  obtain ⟨π, idx, u, norm, bound, unit, words, _, _⟩ :=
    physical_word_phase_relations he prim distinct sq w wn fit
  have cols (j : Fin 4) : |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j| := by
    rw [← abs_offset_unit_mul (unit j), ← words, fit]
  have den : offsetDens e a b 2 = (5:ℕ)^2 :=
    EdgeBinaryDenominator.den_of_24_25 (by simpa [e, directions] using fixed)
  refine ⟨π, idx, u, norm, bound, fun j => ⟨unit j, words j⟩, ?_,
    sign_block_product hf _, sign_blocks_pairwise hf _⟩
  intro i
  have np : ¬ (i : ℕ) ∣ 5 := by
    intro d
    obtain ⟨hp, pf, _⟩ := Nat.mem_primeFactors.mp i.property
    have eq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp d
    exact no5 (eq ▸ pf)
  exact EdgeBinaryDenominator.complementary_indices_at_edge he prim distinct sq den π idx norm bound cols
    (liftPrime he fe i) np

#print axioms signClass_eq_iff
#print axioms sign_block_product
#print axioms prime_dvd_sign_block
#print axioms sign_blocks_pairwise
#print axioms original_word_sign_blocks

end MagicSquareCenter.EdgeBinaryQuartic
