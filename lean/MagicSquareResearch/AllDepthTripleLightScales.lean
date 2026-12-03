import MagicSquareResearch.AllDepthTripleLightTypes

/-! The two even-depth split primes are necessary on the original words at any scale. -/
namespace MagicSquareCenter.AllDepthTripleLight

open ThreePrimeResidual GaussianWords GlobalQuartet PhaseRelations

private theorem scale_relation_kernel {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs = e^2)
    (fit : ∀ j, |offset (w j)| = |directions a b j|)
    (heavy : Fin 4) (sg : Fin 4 → Bool) {m : ℤ} (mn : m ≠ 0) {order : ℕ} (op : 0 < order)
    (rel : (∏ j, gaussPhase (w j) ^ (m * coefficient heavy sg j))^order = 1) :
    ∃ (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ),
      (∀ i, normZ (π i) = (i : ℕ)) ∧ (∀ i j, idx i j ≤ 2 * e.factorization i) ∧
      (∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j|) ∧
      (fun j => (coefficient heavy sg j : ℚ)) ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin := by
  obtain ⟨π, idx, u, N, B, U, F, sub, _⟩ :=
    physical_word_phase_relations he prim distinct sq w wn fit
  have cols (j) : |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j| := by
    rw [←abs_offset_unit_mul (U j), ←F, fit]
  let n (j : Fin 4) := (m * coefficient heavy sg j) * (order : ℤ)
  have E : (∏ j, gaussPhase (w j) ^ n j) = 1 := by
    calc
      _ = ∏ j, (gaussPhase (w j) ^ (m * coefficient heavy sg j)) ^ (order : ℤ) := by
        simp only [n, zpow_mul]
      _ = _ := by rw [Finset.prod_zpow, zpow_natCast, rel]
  have mem : (fun j => (n j : ℚ)) ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin :=
    sub (Submodule.subset_span ⟨n, rfl, by rw [E, one_pow]⟩)
  have E' : (fun j => (n j : ℚ)) = ((m : ℚ) * (order : ℚ)) •
      (fun j => (coefficient heavy sg j : ℚ)) := by
    funext j
    simp only [n, Int.cast_mul, Int.cast_natCast, Pi.smul_apply, smul_eq_mul]
    ring
  have nz : (m : ℚ) * (order : ℚ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast mn) (by exact_mod_cast op.ne')
  rw [E'] at mem
  exact ⟨π, idx, N, B, cols, ((LinearMap.ker (valuationMatrix e idx).mulVecLin).smul_mem_iff nz).mp mem⟩

/-- A torsion relation with signed profile 1112, or any nonzero multiple,
requires two different prime squares in the primitive center root. -/
theorem signed_relation_requires_two_square_primes
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ} (lines : Lines g s) (center : g 1 1 = (e : ℤ)^2)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs = e^2)
    (fit : ∀ j, |offset (w j)| = |directions (g 0 0 - g 1 1) (g 0 2 - g 1 1) j|)
    (heavy : Fin 4) (sg : Fin 4 → Bool) {m : ℤ} (mn : m ≠ 0) {order : ℕ} (op : 0 < order)
    (rel : (∏ j, gaussPhase (w j) ^ (m * coefficient heavy sg j))^order = 1) :
    ∃ (d k p q : ℕ) (a b : ℤ), e = k * d ∧ 0 < d ∧
      Primitive (grid ((d : ℤ)^2) a b) ∧
      (∀ i j, g i j = (k : ℤ)^2 * grid ((d : ℤ)^2) a b i j) ∧
      p.Prime ∧ q.Prime ∧ p ≠ q ∧ p % 4 = 1 ∧ q % 4 = 1 ∧ p^2 * q^2 ∣ d := by
  obtain ⟨he, normal⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨d, k, a, b, z, eq, pos, prim, inj, square, norm, fits, scale, phase⟩ :=
    AllScalesPhase.primitive_words he (by rw [←normal]; exact distinct) (by rw [←normal]; exact sq) w wn fit
  have relation : (∏ j, gaussPhase (z j) ^ (m * coefficient heavy sg j))^order = 1 := by
    simpa only [phase] using rel
  obtain ⟨π, idx, N, B, cols, K⟩ :=
    scale_relation_kernel pos prim inj square z norm fits heavy sg mn op relation
  obtain ⟨p, q, ne, peven, qeven⟩ :=
    physical_two_even_primes pos prim inj square π idx N B cols heavy sg K
  have hp := Nat.mem_primeFactors.mp p.property
  have hq := Nat.mem_primeFactors.mp q.property
  have power (i : d.primeFactors) (I : 2 ∣ d.factorization i) : (i : ℕ)^2 ∣ d := by
    apply ((Nat.mem_primeFactors.mp i.property).1.pow_dvd_iff_le_factorization pos.ne').mpr
    have dep := BinaryDepthPhase.depth_pos pos i
    obtain ⟨v, eqv⟩ := I
    omega
  have pq : (p : ℕ) ≠ (q : ℕ) := fun H => ne (Subtype.val_injective H)
  refine ⟨d, k, p, q, a, b, eq, pos, prim, ?_, hp.1, hq.1, pq,
    primitive_center_prime_mod_four hp.1 hp.2.1 prim square,
    primitive_center_prime_mod_four hq.1 hq.2.1 prim square,
    (Nat.coprime_pow_primes 2 2 hp.1 hq.1 pq).mul_dvd_of_dvd_of_dvd
      (power p peven) (power q qeven)⟩
  have A := scale (0 : Fin 4)
  have B' := scale (1 : Fin 4)
  change g 0 0 - g 1 1 = (k : ℤ)^2 * a at A
  change g 0 2 - g 1 1 = (k : ℤ)^2 * b at B'
  intro i j
  rw [congrFun (congrFun normal i) j, A, B', eq]
  fin_cases i <;> fin_cases j <;> simp [grid] <;> ring

#print axioms signed_relation_requires_two_square_primes

end MagicSquareCenter.AllDepthTripleLight
