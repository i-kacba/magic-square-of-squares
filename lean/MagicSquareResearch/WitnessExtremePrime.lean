import MagicSquareResearch.ExtremePrimeFrame
import Mathlib.Data.Nat.Sqrt

/-! An exhaustive complementary-block certificate for the all-extreme prime. -/

namespace ThreePrimeResidual.FullPrime.Witness

abbrev Index := Fin 3 × Fin 3 × Fin 3

/-- Stripped Gaussian squares for one exponent-one complementary prime. -/
def localWords (p : ℤ) (g : G) : Fin 3 → G := ![star (g^4), (p : G)^2, g^4]

/-- The 27 words, with signs absorbed into the layout. -/
def word (j : Index) : G :=
  localWords 5 ⟨1,2⟩ j.1 * localWords 13 ⟨3,2⟩ j.2.1 * localWords 17 ⟨1,4⟩ j.2.2

private def sumError (i j k : Index) (s t : Bool) : G :=
  word i + signed s (word j) - signed t (word k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem kernel_scan (i : Index) :
    ∀ (j k : Index) (s t : Bool), i ≠ j → i ≠ k → j ≠ k →
      let n := primitiveNorm (sumError i j k s t)
      let q := n.sqrt.sqrt
      q^4 ≠ n ∨ q ≤ 1 ∨ ¬q.Coprime 1105 := by
  rcases i with ⟨a,b,c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide +kernel

private theorem word_odd (i : Index) : (word i).re % 2 = 1 := by
  rcases i with ⟨a,b,c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide +kernel

private theorem sum_nonzero (i j k : Index) (s t : Bool) : sumError i j k s t ≠ 0 := by
  intro h
  have real := congrArg Zsqrtd.re h
  have a := word_odd i
  have b := word_odd j
  have c := word_odd k
  cases s <;> cases t <;> simp [sumError, signed] at real <;> omega

theorem no_coprime_fourth {i j k : Index} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (s t : Bool) {q : ℕ} (big : 1 < q) (coprime : q.Coprime 1105) :
    primitiveNorm (sumError i j k s t) ≠ q^4 := by
  intro equal
  have test := kernel_scan i j k s t hij hik hjk
  have square : q^4 = (q^2)^2 := by ring
  dsimp only at test
  rw [equal, square, Nat.sqrt_eq', Nat.sqrt_eq'] at test
  rcases test with h | h | h
  · exact h square
  · exact (not_le_of_gt big) h
  · exact h coprime

/-- The center is `(1105*q)^2`. This excludes every noncolliding layout
with weights `±1` in the prime row for q and arbitrary weights at 5, 13, 17.
The three displayed indices are those of the two corners and the first edge
after orienting all q factors together. -/
theorem no_block_layout {q : ℕ} (hq : q.Prime) (odd : q%2=1)
    (coprime : q.Coprime 1105) {b : G} (hn : normZ b=q)
    (i : Fin 4 → Index) (h01 : i 0 ≠ i 1) (h02 : i 0 ≠ i 2) (h12 : i 1 ≠ i 2) :
    ¬Layout (proj (b^4) (word (i 0))) (proj (b^4) (word (i 1)))
      (proj (b^4) (word (i 2))) (proj (b^4) (word (i 3))) := by
  intro layout
  obtain ⟨s,t,v,h,_⟩ :=
    (projected_layout_iff (b^4) (fun j => word (i j))).mp layout
  change proj (b^4) (sumError (i 0) (i 1) (i 2) s t) = 0 at h
  exact no_coprime_fourth h01 h02 h12 s t hq.one_lt coprime
    (recover_prime hq odd hn (sum_nonzero _ _ _ _ _) h)

#print axioms no_coprime_fourth
#print axioms no_block_layout

end ThreePrimeResidual.FullPrime.Witness
