import MagicSquareResearch.AllDepthDoublePair

/-! No multiple of the signed double-pair relation on the original words. -/
namespace MagicSquareCenter.AllDepthDoublePair

open ThreePrimeResidual GaussianWords GlobalQuartet PhaseRelations SquarefreeDoublePair

/-- Cancel the rational content of the given grid without changing any of
its four original phases, then keep the Gaussian units in the factorization. -/
theorem signed_double_pair_not_mem_torsion_span (H : MixedGenusTwo.DiskUniqueness)
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ} (lines : Lines g s) (center : g 1 1 = (e : ℤ)^2)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs = e^2)
    (fit : ∀ j, |offset (w j)| = |directions (g 0 0 - g 1 1) (g 0 2 - g 1 1) j|)
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) :
    coefficient σ sg ∉ torsionRelations w := by
  intro rel
  obtain ⟨he, normal⟩ := AllScalesPhase.centered_of_lines lines center (sq 1 1).1
  obtain ⟨d, k, a, b, z, _, pos, prim, inj, square, norm, fits, _, phase⟩ :=
    AllScalesPhase.primitive_words he (by rw [←normal]; exact distinct) (by rw [←normal]; exact sq) w wn fit
  obtain ⟨π, idx, u, N, B, U, F, sub, _⟩ := physical_word_phase_relations pos prim inj square z norm fits
  have cols (j) : |offset (columnWords π (fun i => d.factorization i) idx j)| = |directions a b j| := by
    rw [←abs_offset_unit_mul (U j), ←F, fits]
  have span : torsionRelations w = torsionRelations z := by
    simp only [torsionRelations, phase]
  rw [span] at rel
  exact signed_double_pair_not_mem_kernel H pos prim inj square π idx N B cols σ sg (sub rel)

private theorem mem_torsion_span_of_pow (w : Fin 4 → G) (n : Fin 4 → ℤ)
    {r : ℕ} (rpos : 0 < r) (rel : (∏ j, gaussPhase (w j) ^ n j)^r = 1) :
    (fun j => (n j : ℚ)) ∈ torsionRelations w := by
  let m (j : Fin 4) : ℤ := n j * (r : ℤ)
  have E : (∏ j, gaussPhase (w j) ^ m j) = 1 := by
    calc
      _ = ∏ j, (gaussPhase (w j) ^ n j) ^ (r : ℤ) := by simp only [m, zpow_mul]
      _ = _ := by rw [Finset.prod_zpow, zpow_natCast, rel]
  have M : (fun j => (m j : ℚ)) ∈ torsionRelations w :=
    Submodule.subset_span ⟨m, rfl, by rw [E, one_pow]⟩
  have J : (fun j => (m j : ℚ)) = (r : ℚ) • (fun j => (n j : ℚ)) := by
    funext j
    simp only [m, Int.cast_mul, Int.cast_natCast, Pi.smul_apply, smul_eq_mul, mul_comm]
  have rn : (r : ℚ) ≠ 0 := by exact_mod_cast rpos.ne'
  rw [J] at M
  exact ((torsionRelations w).smul_mem_iff rn).mp M

/-- No nonzero integer multiple of a signed 1:1:2:2 vector has a phase
product of finite order on the supplied words of an eight-line square. -/
theorem no_double_pair_of_lines (H : MixedGenusTwo.DiskUniqueness)
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ} (lines : Lines g s) (center : g 1 1 = (e : ℤ)^2)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs = e^2)
    (fit : ∀ j, |offset (w j)| = |directions (g 0 0 - g 1 1) (g 0 2 - g 1 1) j|)
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool)
    {k : ℤ} (kn : k ≠ 0) {r : ℕ} (rpos : 0 < r) :
    (∏ j, gaussPhase (w j) ^ (k * exponent σ sg j))^r ≠ 1 := by
  intro rel
  have M := mem_torsion_span_of_pow w (fun j => k * exponent σ sg j) rpos rel
  have E : (fun j => ((k * exponent σ sg j : ℤ) : ℚ)) = (k : ℚ) • coefficient σ sg := by
    rw [←cast_exponent]
    funext j
    simp only [Int.cast_mul, Pi.smul_apply, smul_eq_mul]
  have nz : (k : ℚ) ≠ 0 := by exact_mod_cast kn
  rw [E] at M
  have mem := ((torsionRelations w).smul_mem_iff nz).mp M
  exact signed_double_pair_not_mem_torsion_span H lines center distinct sq w wn fit σ sg mem

#print axioms signed_double_pair_not_mem_torsion_span
#print axioms no_double_pair_of_lines

end MagicSquareCenter.AllDepthDoublePair
