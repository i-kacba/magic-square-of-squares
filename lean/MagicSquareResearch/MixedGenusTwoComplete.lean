import MagicSquareResearch.MixedAbelSixResidues
import MagicSquareResearch.MixedAbelAnchorTraceSum
import MagicSquareResearch.MixedAbelZeroTraceSum
import MagicSquareResearch.MixedAbelInfinityTraceSum
import MagicSquareResearch.MixedPhaseRepeatedSplit
import MagicSquareResearch.BinaryDepthPhase

/-! The two Chabauty disks and their consequence for the four physical phases. -/
namespace MagicSquareCenter.MixedGenusTwo
open MixedAbelActualExpansions

set_option maxHeartbeats 1000000 in
theorem disk_uniqueness : DiskUniqueness := by
  apply disk_uniqueness_of_fibre_residues
  intro P Q z a b v W form x y h hx xn m n f rel c M U V j
  refine ⟨?_,anchor_residue_sum P Q true a b h z hx m n f rel c U j,
    anchor_residue_sum P Q false a b h z hx m n f rel c V j⟩
  cases z with
  | true => exact zero_residue_sum a b v W form h hx xn m n f rel c M j
  | false => exact infinity_residue_sum a b v W form h hx xn m n f rel c M j

theorem excluded {u y s : ℚ} (un : u≠0) (Y : y^2=SquarefreeDoublePair.mixedOctic u)
    (S : s^2=1+u^2) : False := excluded_of_disk_uniqueness disk_uniqueness un Y S

theorem common_squares_iff (x : ℚ) :
    (IsSquare x ∧ IsSquare (MixedPairHalf.D x) ∧ IsSquare (1+x)) ↔ x=0 := by
  constructor
  · intro test
    obtain ⟨u,y,s,rfl,hu,hs⟩ := (MixedPairHalf.common_abscissa_iff x).mpr test
    by_cases zero : u=0
    · simp [zero]
    · exact (excluded zero hu hs).elim
  · rintro rfl
    simp [MixedPairHalf.D]

end MagicSquareCenter.MixedGenusTwo

namespace MagicSquareCenter.PhaseRelations
open ThreePrimeResidual GlobalQuartet GaussianWords

theorem rank_four_of_squarefree {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|) :
    (valuationMatrix e idx).rank=4 :=
  rank_four_of_disk_uniqueness MixedGenusTwo.disk_uniqueness he sf prim distinct sq π idx norm bound fit

/-- The factor depths may be arbitrary when each word uses its local factor
at an endpoint or at the midpoint. -/
theorem rank_four_of_binary_indices {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (binary : BinaryDepthPhase.BinaryIndices e idx) :
    (valuationMatrix e idx).rank=4 :=
  BinaryDepthPhase.rank_four_of_disk_uniqueness MixedGenusTwo.disk_uniqueness he prim distinct sq π idx norm bound fit binary

theorem independent_phases_of_squarefree {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2) (sf : Squarefree e)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (n : Fin 4 → ℤ) : (∏ j, gaussPhase (w j)^n j)^4=1 ↔ n=0 :=
  independent_phases_of_disk_uniqueness MixedGenusTwo.disk_uniqueness lines center sf distinct sq w wn fit n

/-- Arbitrary powers of 2 and of inert primes in the original center do not
affect the conclusion. Only the multiplicities of its split primes matter. -/
theorem independent_phases_of_simple_split_primes
    {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1=(e:ℤ)^2)
    (simple : ∀ p : ℕ, p.Prime → p%4=1 → ¬p^2∣e)
    (distinct : g.Injective2) (sq : ∀ i j, PositiveSquare (g i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions (g 0 0-g 1 1) (g 0 2-g 1 1) j|)
    (n : Fin 4 → ℤ) : (∏ j, gaussPhase (w j)^n j)^4=1 ↔ n=0 := by
  refine ⟨fun rel => ?_,fun zero => by simp [zero]⟩
  by_contra ne
  obtain ⟨d,k,p,_,_,root,_,hp,split,square,_,_⟩ :=
    repeated_split_of_relation MixedGenusTwo.disk_uniqueness lines center distinct sq w wn fit ne rel
  exact simple p hp split (square.trans (root ▸ dvd_mul_left d k))

#print axioms independent_phases_of_simple_split_primes
#print axioms MixedGenusTwo.disk_uniqueness
#print axioms MixedGenusTwo.excluded
#print axioms MixedGenusTwo.common_squares_iff
#print axioms rank_four_of_binary_indices
#print axioms rank_four_of_squarefree
#print axioms independent_phases_of_squarefree
end MagicSquareCenter.PhaseRelations
