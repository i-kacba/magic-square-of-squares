import MagicSquareResearch.EFEPhaseFibers

/-! A phase with an odd prime Gaussian norm cannot belong to a torsion fiber. -/
namespace ThreePrimeResidual.EFERunge.ACFibers

open EFEPhaseFibers

theorem phase_pow_ne_one {p : ℕ} (hp : p.Prime) (po : p % 2 = 1)
    {a : G} (na : normZ a = p) {n : ℕ} (hn : 0 < n) :
    (phase a)^n ≠ 1 := by
  intro h
  have a0 := generator_ne hp na
  have star0 : star a ≠ 0 := by simpa using a0
  have E : emb ((a^2)^n) / emb (((star a)^2)^n) = 1 := by
    simpa only [phase, div_pow, map_pow] using h
  have cross := (div_eq_iff (emb_ne (pow_ne_zero n (pow_ne_zero 2 star0)))).mp E
  rw [one_mul] at cross
  obtain ⟨P⟩ := component hp po na
  let : Fact (1 < p^2) := ⟨by have := hp.two_le; nlinarith⟩
  have L := congrArg P.f ((IsFractionRing.injective G K) cross)
  simp only [map_pow, P.kill, zero_pow hn.ne'] at L
  exact ((P.other.pow 2).pow n).ne_zero L.symm

/-- Fourth-root rotations preserve the obstruction at a torsion phase. -/
theorem rotated_phase_pow_four_ne_one {p : ℕ} (hp : p.Prime) (po : p % 2 = 1)
    {a : G} (na : normZ a = p) {u : K} (hu : u^4 = 1) :
    (u * phase a)^4 ≠ 1 := by
  intro h
  apply phase_pow_ne_one hp po na (n := 4) (by decide)
  simpa only [mul_pow, hu, one_mul] using h

#print axioms phase_pow_ne_one
#print axioms rotated_phase_pow_four_ne_one

end ThreePrimeResidual.EFERunge.ACFibers
