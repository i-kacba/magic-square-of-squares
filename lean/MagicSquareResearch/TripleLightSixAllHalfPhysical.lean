import MagicSquareResearch.TripleLightSixAllHalfWords
import MagicSquareResearch.TripleLightSixAllHalfEdge

/-! The edge case on the same three actual prime rows, without a height bound. -/
namespace MagicSquareCenter.TripleLightSixAllHalf
open ThreePrimeResidual GaussianWords GlobalQuartet PhaseRelations
open AllDepthTripleLight (pattern columnSign)
open ThreePrimeResidual.SharedEdge (SkewPrime)
open ThreePrimeResidual.SharedEdge.Balanced (Sign)
open ThreePrimeResidual.SharedCornerBalanced (Fits)

private def edgeOrder (h : Fin 4) : Fin 3 → Fin 4 := ![0,1,otherEdge h]

private theorem edge_places : ∀ h : Fin 4, 2≤h.val →
    Function.Injective (edgeOrder h) ∧ (∀ i, edgeOrder h i ≠ h) ∧
    ThreePrimeResidual.SharedEdge.Balanced.weight h 0 = 1 ∧
    ThreePrimeResidual.SharedEdge.Balanced.weight h 1 = 1 ∧
    ThreePrimeResidual.SharedEdge.Balanced.weight h (otherEdge h) = 2 := by decide +kernel

/-- At a heavy edge, all three primes satisfy the factor-two residue test.
The other edge is determined up to a primitive eighth-power direction by
the two actual corner-tagged Gaussian generators and the signed equations. -/
theorem physical_edge_reconstruction {e : ℕ} {a b : ℤ} (he : 0 < e)
    (prim : Primitive (grid ((e:ℤ)^2) a b))
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (card : Fintype.card e.primeFactors = 3)
    (depth : ∀ i : e.primeFactors, e.factorization i = 2)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i) = (i:ℕ))
    (bound : ∀ i j, idx i j ≤ 2*e.factorization i)
    (fit : ∀ j, Fits (columnWords π (fun i => e.factorization i) idx j) a b j)
    (heavy : Fin 4) (sg : Fin 4 → Bool) (tag : e.primeFactors → Fin 4) (r : e.primeFactors → Bool)
    (light : ∀ i, tag i ≠ heavy) (edge : 2 ≤ heavy.val)
    (row : ∀ i j, (signInt (r i) : ℚ) * (signInt (columnSign heavy sg j) : ℚ) *
      weight (e.factorization i) (idx i j) = pattern heavy (tag i) true j) :
    ∃ (I : Fin 3 ≃ e.primeFactors) (V : Fin 3 → G),
      (∀ i, tag (I i) = edgeOrder heavy i) ∧ (∀ i, normZ (V i) = (I i:ℕ)) ∧
      (∀ i, SkewPrime (I i : ℕ)) ∧ ((I 0 : ℕ):ℤ)*(I 1 : ℕ) ≤ ((I 2 : ℕ):ℤ)^2 ∧
      ∃ (s t u v k : ℤ), Sign s ∧ Sign t ∧ Sign u ∧ Sign v ∧ k≠0 ∧
        edgeKernel (V 0) (V 1) s t u=(k:G)*star (V 2 ^ 8) ∧
        v*offset (heavyWord (V 0) (V 1) (V 2)) =
          s*offset (lightWord (V 0) (V 1) (V 2))-t*offset (lightWord (V 1) (V 0) (V 2)) := by
  obtain ⟨Ji,Jh,w0,w1,w2⟩ := edge_places heavy edge
  obtain ⟨I,V,tagEq,N,F0,F1,F2,FH⟩ := physical_words he distinct card depth π idx norm bound fit
    heavy sg tag r light row (edgeOrder heavy) Ji Jh
  have P (i : Fin 3) := Nat.mem_primeFactors.mp (I i).property
  have mod4 (i : Fin 3) : (I i : ℕ) % 4 = 1 :=
    primitive_center_prime_mod_four (P i).1 (P i).2.1 prim sq
  have odd (i : Fin 3) : (I i : ℕ) % 2 = 1 := by have H := mod4 i; omega
  have oddNorm (i : Fin 3) : Odd (normZ (V i)) := by
    rw [N]
    exact_mod_cast Nat.odd_iff.mpr (odd i)
  have ne (i j : Fin 3) (h : i ≠ j) : (I i : ℕ) ≠ (I j : ℕ) :=
    fun H => h (I.injective (Subtype.val_injective H))
  change Fits (lightWord (V 0) (V 1) (V 2)) a b 0 at F0
  change Fits (lightWord (V 1) (V 0) (V 2)) a b 1 at F1
  change Fits (lightWord (V 2) (V 0) (V 1)) a b (otherEdge heavy) at F2
  have L (i : Fin 3) : edgeOrder heavy i ≠ heavy := Jh i
  have A := skew_weights (P 0).1 (P 2).1 (P 1).1
    (ne 0 2 (by decide)) (ne 0 1 (by decide)) (ne 2 1 (by decide))
    (mod4 0) (mod4 2) (N 0) (N 2) (N 1) (L 0) (L 2) w0 w2
    (by rwa [←lightWord_swap]) F2 (by rwa [←heavyWord_swap₂])
  have B := skew_weights (P 1).1 (P 2).1 (P 0).1
    (ne 1 2 (by decide)) (ne 1 0 (by decide)) (ne 2 0 (by decide))
    (mod4 1) (mod4 2) (N 1) (N 2) (N 0) (L 1) (L 2) w1 w2
    (by rwa [←lightWord_swap]) (by rwa [←lightWord_swap])
    (by rwa [←heavyWord_swap₂,←heavyWord_swap₁])
  have E := equal_weight_bound (P 0).1 (P 1).1 (P 2).1 (ne 0 1 (by decide))
    (odd 0) (odd 1) (odd 2) (N 0) (N 1) (N 2) (L 0) (L 1) w0 w1 F0 F1 FH
  have F := (edge_reconstruction (P 2).1 (odd 2) (N 2) (oddNorm 0) (oddNorm 1) edge).mp
    ⟨a,b,F0,F1,F2,FH⟩
  refine ⟨I,V,tagEq,N,?_,E,F⟩
  intro i
  fin_cases i
  · exact A.1
  · exact B.1
  · exact A.2

#print axioms physical_edge_reconstruction
end MagicSquareCenter.TripleLightSixAllHalf

