import MagicSquareResearch.BinaryDepthPhaseProfiles
import MagicSquareResearch.SquarefreeMixedPoint

/-! The mixed-point obstruction for all binary primitive centers. -/
namespace MagicSquareCenter.BinaryDepthPhase

open ThreePrimeResidual GaussianWords PhaseRelations SquarefreeDoublePair

private theorem sharpen_layout {e : ℕ} {a b : ℤ} (he : 0<e) {i j : Fin 4}
    (prime : ∀ k : Fin 4, k=i ∨ k=j → ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣e ∧
      (p:ℤ)^2∣directions a b k ∧ ∀ l : Fin 4, l≠k → ¬(p:ℤ)∣directions a b l)
    (T : LayoutTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) i j) :
    BalancedLayoutTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) i j := by
  let x := (a:ℚ)/(e:ℚ)^2
  let y := (b:ℚ)/(e:ℚ)^2
  have aTest (H : (0:Fin 4)=i ∨ (0:Fin 4)=j) (s : Bool) :
      MixedTest x (if s then y else -y) → PositiveMixedTest x (if s then y else -y) := by
    obtain ⟨p,hp,po,pe,P,N⟩ := prime 0 H
    have pa : (p:ℤ)∣a := (dvd_pow_self _ (by decide : 2≠0)).trans P
    have pb : ¬(p:ℤ)∣b := N 1 (by decide)
    cases s
    · simpa only [Bool.false_eq_true,if_false,x,y,Int.cast_neg,neg_div] using
        (mixed_positive_of_balanced hp po he pe pa (fun h => pb (dvd_neg.mp h)) (b:= -b))
    · simpa [x,y] using (mixed_positive_of_balanced hp po he pe pa pb)
  have bTest (H : (1:Fin 4)=i ∨ (1:Fin 4)=j) (s : Bool) :
      MixedTest y (if s then x else -x) → PositiveMixedTest y (if s then x else -x) := by
    obtain ⟨p,hp,po,pe,P,N⟩ := prime 1 H
    have pb : (p:ℤ)∣b := (dvd_pow_self _ (by decide : 2≠0)).trans P
    have pa : ¬(p:ℤ)∣a := N 0 (by decide)
    cases s
    · simpa only [Bool.false_eq_true,if_false,x,y,Int.cast_neg,neg_div] using
        (mixed_positive_of_balanced hp po he pe pb (fun h => pa (dvd_neg.mp h)) (b:= -a))
    · simpa [x,y] using (mixed_positive_of_balanced hp po he pe pb pa)
  fin_cases i <;> fin_cases j
  all_goals first
    | exact T
    | exact aTest (by decide) true T
    | exact aTest (by decide) false T
    | exact bTest (by decide) true T
    | exact bTest (by decide) false T

private theorem mixed_positions {a b : ℚ} {i j : Fin 4} (H : MixedLayoutTest a b i j) :
    (i.val < 2 ∧ 2 ≤ j.val) ∨ (j.val < 2 ∧ 2 ≤ i.val) := by
  fin_cases i <;> fin_cases j <;> first | decide | exact False.elim H

/-- At every binary primitive center, a rank-three physical matrix forces
a point on the mixed curve with the extra half-angle square. -/
theorem rank_three_implies_mixed_point {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (binary : BinaryIndices e idx) (rank : (valuationMatrix e idx).rank≤3) :
    HasMixedPoint := by
  obtain ⟨_,σ,sg,K⟩ := physical_double_pair he prim distinct sq π idx norm bound fit binary rank
  have rows := all_double_pair_rows he prim distinct sq π idx norm bound fit binary σ sg K
  have t := physical_layout_test he distinct π idx norm bound fit σ sg K
  have balance := balanced_prime_of_doubled prim sq π idx norm bound fit σ sg rows
  have p k (H : k=σ.symm 2 ∨ k=σ.symm 3) := balance k (by
    rcases H with E|E <;> rw [E,σ.apply_symm_apply] <;> decide)
  have sharp := sharpen_layout he p t
  have mixed := mixed_positions (mixed_layout_of_balanced (σ.symm.injective.ne (by decide)) sharp)
  exact MixedPairHalf.balanced_layout_mixed_curve he _ (columnWords_norm he π idx norm bound) fit mixed sharp

/-- Disk uniqueness excludes every nontrivial relation on the original
four words at an arbitrary-depth binary primitive center. -/
theorem rank_four_of_disk_uniqueness (H : MixedGenusTwo.DiskUniqueness)
    {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (binary : BinaryIndices e idx) :
    (valuationMatrix e idx).rank=4 := by
  by_cases low : (valuationMatrix e idx).rank≤3
  · obtain ⟨_,_,_,un,_,Y,S⟩ := rank_three_implies_mixed_point he prim distinct sq π idx norm bound fit binary low
    exact (MixedGenusTwo.excluded_of_disk_uniqueness H un Y S).elim
  · have cap := (valuationMatrix e idx).rank_le_card_width
    rw [Fintype.card_fin] at cap
    omega

#print axioms rank_three_implies_mixed_point
#print axioms rank_four_of_disk_uniqueness
end MagicSquareCenter.BinaryDepthPhase

