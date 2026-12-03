import MagicSquareResearch.SquarefreeDoublePairCurves
import MagicSquareResearch.SquarefreeDoublePairMixed
import MagicSquareResearch.HeavyCornerEleven
import MagicSquareResearch.HeavyEdgeIsogeny

/-! The four mixed placements left by the physical squarefree profile. -/
namespace MagicSquareCenter.SquarefreeDoublePair

open ThreePrimeResidual ThreePrimeResidual.Physical
open PhaseRelations (columnWords)
open GaussianWords (weight valuationMatrix)

/-- The positive-sign pair witness for each of the remaining unordered
placements. Offsets are signed so the doubled edge is the sum direction. -/
def MixedLayoutTest (a b : ℚ) (i j : Fin 4) : Prop :=
  match (min i.val j.val,max i.val j.val) with
  | (0,2) => PositiveMixedTest a b
  | (0,3) => PositiveMixedTest a (-b)
  | (1,2) => PositiveMixedTest b a
  | (1,3) => PositiveMixedTest b (-a)
  | _ => False

/-- Neither unmixed arrangement survives the rational point classifications. -/
theorem mixed_layout_of_balanced {a b : ℚ} {i j : Fin 4} (N : i≠j)
    (T : BalancedLayoutTest a b i j) : MixedLayoutTest a b i j := by
  have C : ¬LayoutTest a b 0 1 := by
    rintro ⟨r,t,⟨rn,tn,unit⟩,Q⟩
    obtain ⟨z,h⟩ := Q.exists_sq
    exact HeavyCornerEleven.no_corner_pair rn tn unit h.symm
  have E : ¬LayoutTest a b 2 3 := by
    rintro ⟨r,t,circ,Q⟩
    obtain ⟨z,h⟩ := Q.exists_sq
    obtain ⟨on,pos⟩ := edge_curve_point circ h.symm
    exact pos.ne' (HeavyEdgeIsogeny.original_x_eq_zero on)
  fin_cases i <;> fin_cases j
  all_goals first | exact T | contradiction

/-- Every squarefree physical rank-three residue has all four projective
row types. Its doubled columns consist of one corner and one edge, and
the normalized pair data have the positive product sign. -/
theorem residual_mixed_layout {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (rank : (valuationMatrix e idx).rank≤3) :
    (valuationMatrix e idx).rank=3 ∧ ∃ σ sg,
      coefficient σ sg ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin ∧
      (∀ t : Fin 4, ∃ i : e.primeFactors,
        (fun j => weight (e.factorization i) (idx i j))=rowVector σ sg t ∨
        (fun j => weight (e.factorization i) (idx i j))= -(rowVector σ sg t)) ∧
      (∀ k : Fin 4, 2 ≤ (σ k).val → ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣e ∧
        (p:ℤ)^2∣directions a b k ∧ ∀ l : Fin 4, l≠k → ¬(p:ℤ)∣directions a b l) ∧
      MixedLayoutTest ((a:ℚ)/(e:ℚ)^2) ((b:ℚ)/(e:ℚ)^2) (σ.symm 2) (σ.symm 3) := by
  obtain ⟨R,σ,sg,K,rows,primes,T⟩ :=
    residual_balanced_layout he sf prim distinct sq π idx norm bound fit rank
  exact ⟨R,σ,sg,K,rows,primes,mixed_layout_of_balanced (σ.symm.injective.ne (by decide)) T⟩

#print axioms mixed_layout_of_balanced
#print axioms residual_mixed_layout
end MagicSquareCenter.SquarefreeDoublePair
