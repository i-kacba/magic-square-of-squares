import MagicSquareResearch.AllDepthTripleLightDivisor

/-! A quantitative balance constraint on the six normalized row blocks. -/
namespace MagicSquareCenter.AllDepthTripleLight

open ThreePrimeResidual GaussianWords GlobalQuartet PhaseRelations

def zeroBlockNorm {e : ℕ} (tag : e.primeFactors → Fin 4) (half : e.primeFactors → Bool)
    (o : Fin 4) : ℕ :=
  ∏ i : e.primeFactors, if half i then 1 else if tag i = o then (i : ℕ)^e.factorization i else 1

/-- Only half the actual depths are used in each half-heavy block root. -/
def halfBlockNorm {e : ℕ} (tag : e.primeFactors → Fin 4) (half : e.primeFactors → Bool)
    (keep : Fin 4 → Bool) : ℕ :=
  ∏ i : e.primeFactors, if half i then
    (if keep (tag i) then (i : ℕ)^(e.factorization i / 2) else 1) else 1

private def retainedDepth {e : ℕ} (tag : e.primeFactors → Fin 4) (half : e.primeFactors → Bool)
    (o : Fin 4) (i : e.primeFactors) : ℕ :=
  if half i then (if tag i = o then 3 * (e.factorization i / 2) else 0)
  else if tag i = o then 2 * e.factorization i else e.factorization i

private theorem product_eq {e : ℕ} (he : 0 < e) (tag : e.primeFactors → Fin 4)
    (half : e.primeFactors → Bool) (even : ∀ i, half i = true → 2 ∣ e.factorization i) (o : Fin 4) :
    (∏ i : e.primeFactors, (i : ℕ)^retainedDepth tag half o i) *
      halfBlockNorm tag half (fun j => decide (j ≠ o))^2 =
    e * zeroBlockNorm tag half o * halfBlockNorm tag half (fun j => decide (j = o)) := by
  calc
    _ = (∏ i : e.primeFactors, (i : ℕ)^e.factorization i) *
        zeroBlockNorm tag half o * halfBlockNorm tag half (fun j => decide (j = o)) := by
      unfold zeroBlockNorm halfBlockNorm
      simp only [←Finset.prod_pow, ←Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      cases hi : half i
      · by_cases T : tag i = o
        · simp [retainedDepth, hi, T, ←pow_add] <;> congr 1 <;> omega
        · simp [retainedDepth, hi, T]
      · obtain ⟨d, hd⟩ := even i hi
        by_cases T : tag i = o
        · simp [retainedDepth, hi, T, hd, ←pow_add] <;> congr 1 <;> omega
        · simp [retainedDepth, hi, T, hd, pow_two, ←pow_add] <;> congr 1 <;> omega
    _ = e * zeroBlockNorm tag half o * halfBlockNorm tag half (fun j => decide (j = o)) := by
      have root : (∏ i : e.primeFactors, (i : ℕ)^e.factorization i) = e :=
        (Nat.prod_primeFactors_coe_pow_factorization he.ne').symm
      exact congrArg
        (fun n : ℕ => n * zeroBlockNorm tag half o * halfBlockNorm tag half (fun j => decide (j = o)))
        root

private theorem retained_le {e : ℕ} (he : 0 < e)
    (idx : e.primeFactors → Fin 4 → ℕ) (bound : ∀ i j, idx i j ≤ 2 * e.factorization i)
    (heavy o : Fin 4) (sg : Fin 4 → Bool)
    (tag : e.primeFactors → Fin 4) (half r : e.primeFactors → Bool)
    (row : ∀ i j, (signInt (r i) : ℚ) * (signInt (columnSign heavy sg j) : ℚ) *
      weight (e.factorization i) (idx i j) = pattern heavy (tag i) (half i) j)
    (even : ∀ i, half i = true → 2 ∣ e.factorization i)
    (i : e.primeFactors) (j : Fin 4) (ne : j ≠ o) :
    retainedDepth tag half o i ≤ onSide (r i) (columnSign heavy sg j) (e.factorization i) (idx i j) := by
  let k := e.factorization i
  let t := onSide (r i) (columnSign heavy sg j) k (idx i j)
  have hk : (0 : ℚ) < k := by exact_mod_cast BinaryDepthPhase.depth_pos he i
  have E : (t : ℚ) - k = pattern heavy (tag i) (half i) j * (k : ℚ) :=
    (div_eq_iff hk.ne').mp ((onSide_weight (r i) (columnSign heavy sg j) (bound i j)).trans (row i j))
  change retainedDepth tag half o i ≤ t
  cases hi : half i
  · have E' : (t : ℚ) - k = pattern heavy (tag i) false j * (k : ℚ) := by rw [hi] at E; exact E
    by_cases T : tag i = o
    · have Pat : pattern heavy (tag i) false j = 1 := by
        by_cases h : j = heavy <;> simp [pattern, h, T, ne]
      rw [Pat] at E'
      have cap : 2 * (k : ℚ) ≤ t := by linarith
      simpa only [retainedDepth, hi, Bool.false_eq_true, if_false, T, if_true] using
        (show 2 * k ≤ t by exact_mod_cast cap)
    · have Pat : 0 ≤ pattern heavy (tag i) false j := by
        unfold pattern
        split
        · norm_num
        · split <;> norm_num
      have N : 0 ≤ (t : ℚ) - k := by
        rw [E']
        exact mul_nonneg Pat (le_of_lt hk)
      have cap : (k : ℚ) ≤ t := sub_nonneg.mp N
      simpa only [retainedDepth, hi, Bool.false_eq_true, if_false, T] using
        (show k ≤ t by exact_mod_cast cap)
  · by_cases T : tag i = o
    · obtain ⟨d, hd⟩ := even i hi
      have K : e.factorization i / 2 = d := by omega
      have C : (k : ℚ) = 2 * (d : ℚ) := by exact_mod_cast hd
      rw [hi, T, C] at E
      have cap : 3 * (d : ℚ) ≤ t := by
        by_cases h : j = heavy
        · norm_num [pattern, h] at E
          linarith
        · norm_num [pattern, h, ne] at E
          linarith
      simpa only [retainedDepth, hi, if_true, T, K] using (show 3 * d ≤ t by exact_mod_cast cap)
    · simp [retainedDepth, hi, T]

/-- Delete a light column o and retain the normalized orientations on the
other three. Writing A for its zero-light block, B for its half-heavy
block root, and C for the product of the other half-heavy block roots,
the actual grid requires (A B)^2 < K C^4, with K determined by the layout. -/
theorem block_balance {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (distinct : (grid ((e : ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i : ℕ)) (bound : ∀ i j, idx i j ≤ 2 * e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)| = |directions a b j|)
    (heavy o : Fin 4) (sg : Fin 4 → Bool)
    (tag : e.primeFactors → Fin 4) (half r : e.primeFactors → Bool)
    (row : ∀ i j, (signInt (r i) : ℚ) * (signInt (columnSign heavy sg j) : ℚ) *
      weight (e.factorization i) (idx i j) = pattern heavy (tag i) (half i) j)
    (even : ∀ i, half i = true → 2 ∣ e.factorization i) :
    (((zeroBlockNorm tag half o : ℕ) : ℤ) * (halfBlockNorm tag half (fun j => decide (j = o)) : ℤ))^2 <
      (if o.val < 2 then 2 else 3) * (halfBlockNorm tag half (fun j => decide (j ≠ o)) : ℤ)^4 := by
  let A := zeroBlockNorm tag half o
  let B := halfBlockNorm tag half (fun j => decide (j = o))
  let C := halfBlockNorm tag half (fun j => decide (j ≠ o))
  let d := retainedDepth tag half o
  let g : ℕ := ∏ i : e.primeFactors, (i : ℕ)^d i
  let q : ℤ := if o.val < 2 then 2 else 3
  have Cpos : 0 < C := by
    unfold C halfBlockNorm
    apply Finset.prod_pos
    intro i _
    have ip := (Nat.mem_primeFactors.mp i.property).1.pos
    cases hi : half i
    · simp
    · by_cases T : tag i = o
      · simp [T]
      · simpa [T] using pow_pos ip (e.factorization i / 2)
  have E : (g : ℤ) * (C : ℤ)^2 = (e : ℤ) * (A : ℤ) * (B : ℤ) := by
    exact_mod_cast product_eq he tag half even o
  have cap : (g : ℤ)^2 < q * (e : ℤ)^2 :=
    divisor_bound he prim distinct sq π idx norm bound fit o r (columnSign heavy sg) d
      (retained_le he idx bound heavy o sg tag half r row even)
  change ((A : ℤ) * (B : ℤ))^2 < q * (C : ℤ)^4
  apply lt_of_mul_lt_mul_right (a := (e : ℤ)^2) _ (sq_nonneg _)
  calc
    _ = ((e : ℤ) * (A : ℤ) * (B : ℤ))^2 := by ring
    _ = (g : ℤ)^2 * (C : ℤ)^4 := by rw [←E]; ring
    _ < (q * (e : ℤ)^2) * (C : ℤ)^4 :=
      mul_lt_mul_of_pos_right cap (pow_pos (by exact_mod_cast Cpos) _)
    _ = _ := by ring

#print axioms block_balance

end MagicSquareCenter.AllDepthTripleLight
