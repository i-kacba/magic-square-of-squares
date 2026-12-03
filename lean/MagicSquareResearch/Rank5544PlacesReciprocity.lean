import MagicSquareResearch.Corner5544Pairing

namespace MagicSquareRank5544
open MagicSquareCorner5544

abbrev HilbertReciprocityStatement := ∀ (x y : ℤ), x≠0 → y≠0 → ∀ S : Finset ℕ,
  2∈S → (∀ p : ℕ, p.Prime → p ∣ x.natAbs*y.natAbs → p∈S) →
  (∀ p∈S, Nat.Prime p) →
  (∏ p ∈ S, hilbertFormula p x y) = (if x<0 ∧ y<0 then (-1:ℤ) else 1)

/-- For any three nonzero integer pairs, collect the prime support and cancel
the places where the product of the three symbols is one. -/
theorem finite_product_of_reciprocity (recip : HilbertReciprocityStatement)
    (x y : Fin 3 → ℤ) (hx : ∀ i, x i≠0) (hy : ∀ i, y i≠0)
    (good : ∀ p : ℕ, p.Prime → p∉bad → (∏ i : Fin 3, hilbertFormula p (x i) (y i))=1) :
    (∏ p ∈ bad.toFinset, ∏ i : Fin 3, hilbertFormula p (x i) (y i)) =
      ∏ i : Fin 3, (if x i<0 ∧ y i<0 then (-1:ℤ) else 1) := by
  let support (i : Fin 3) := ((x i).natAbs*(y i).natAbs).primeFactors
  let S := bad.toFinset ∪ Finset.univ.biUnion support
  have sub : bad.toFinset ⊆ S := Finset.subset_union_left
  have primes {p : ℕ} (hm : p∈S) : p.Prime := by
    rcases Finset.mem_union.mp hm with hb|hs
    · exact (by decide +kernel : ∀ q∈bad, Nat.Prime q) p (List.mem_toFinset.mp hb)
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hs
      exact (Nat.mem_primeFactors.mp hi).1
  have extend (i : Fin 3) (p : ℕ) (hp : p.Prime) (div : p∣(x i).natAbs*(y i).natAbs) : p∈S := by
    apply Finset.mem_union_right
    apply Finset.mem_biUnion.mpr
    exact ⟨i,Finset.mem_univ _,Nat.mem_primeFactors.mpr ⟨hp,div,mul_ne_zero
      (Int.natAbs_ne_zero.mpr (hx i)) (Int.natAbs_ne_zero.mpr (hy i))⟩⟩
  have two := sub (by decide +kernel : 2∈bad.toFinset)
  calc
    _ = ∏ p ∈ S, ∏ i : Fin 3, hilbertFormula p (x i) (y i) :=
      Finset.prod_subset sub (fun p ps pb => good p (primes ps) (by simpa using pb))
    _ = ∏ i : Fin 3, ∏ p ∈ S, hilbertFormula p (x i) (y i) := Finset.prod_comm
    _ = _ := Finset.prod_congr rfl fun i _ =>
      recip (x i) (y i) (hx i) (hy i) S two (extend i) (fun _ pm => primes pm)

#print axioms finite_product_of_reciprocity
end MagicSquareRank5544

