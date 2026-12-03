import MagicSquareResearch.SquarefreeDenseBlocks
import MagicSquareResearch.ThreePrimeBinaryCoherence
import MagicSquareResearch.TwoPrimeCenterShapes

/-! The 1:1:2:3 and 1:2:2:3 profiles force a coherent physical deletion. -/
namespace MagicSquareCenter.SquarefreeThreeRowProfiles

open ThreePrimeResidual ThreePrimeResidual.Physical.Binary
open MagicSquareCenter.SquarefreeDenseBlocks (digitWeight signedCoefficient physical_blocks_of_kernel)
open MagicSquareCenter.GaussianWords (weight)

inductive Profile
  | oneOneTwoThree
  | oneTwoTwoThree

def weights : Profile → Fin 4 → ℚ
  | .oneOneTwoThree => ![1,1,2,3]
  | .oneTwoTwoThree => ![1,2,2,3]

/-- Columns are ordered by the coefficient positions. A ternary digit is
the corresponding exponent row entry plus one. -/
def columns : Profile → Matrix3
  | .oneOneTwoThree => ![![2,2,1],![2,1,2],![0,2,2],![1,0,0]]
  | .oneTwoTwoThree => ![![2,2,2],![2,1,0],![1,2,0],![0,0,2]]

/-- For either weight profile these are exactly its three projective
row types with at most one balanced entry. -/
theorem row_patterns : ∀ (p : Profile) (v : Fin 4 → Digit),
    ((∃ o : Fin 4, ∀ j, j≠o → v j≠1) ∧ (∑ j, weights p j*digitWeight (v j))=0) ↔
      ∃ t : Fin 3, v=(fun j => columns p j t) ∨ v=(fun j => complement (columns p j t)) := by
  intro p
  cases p <;> decide +kernel

/-- The coherent triple uniquely omits the weight 2 in 1:1:2:3 and
the weight 1 in 1:2:2:3. -/
def omittedIndex : Profile → Fin 4
  | .oneOneTwoThree => 2
  | .oneTwoTwoThree => 0

private theorem ordered_coherence : ∀ (p : Profile) (o : Fin 4),
    (∃ h : Fin 4, ∀ j : Fin 4, j≠o → compatible h (columns p j)) ↔ o=omittedIndex p := by
  intro p
  cases p <;> decide +kernel

private theorem retained_complete : ∀ o j : Fin 4, j≠o →
    ∃ k : Fin 3, ThreePrimeResidual.Physical.retained o k=j := by
  decide +kernel

/-- The omitted position is transported back to the original physical
column. In particular it can be either a corner or an edge. -/
theorem coherent_iff {p : Profile} (σ : Equiv.Perm (Fin 4)) (o : Fin 4) :
    Coherent (fun j => columns p (σ j)) o ↔ σ o=omittedIndex p := by
  rw [←ordered_coherence]
  constructor
  · rintro ⟨axis,H⟩
    refine ⟨axis,fun j ne => ?_⟩
    have I : σ.symm j≠o := fun E => ne (by rw [←E,σ.apply_symm_apply])
    obtain ⟨k,K⟩ := retained_complete o (σ.symm j) I
    have Hk := H k
    change compatible axis (columns p (σ (ThreePrimeResidual.Physical.retained o k))) at Hk
    rwa [K,σ.apply_symm_apply] at Hk
  · rintro ⟨axis,H⟩
    refine ⟨axis,fun k => ?_⟩
    apply H
    exact σ.injective.ne (TwoPrimeCenter.retained_ne o k)

/-- All permutations are rejected before assignment to a binary class. -/
theorem catalogue_rejects : ∀ (p : Profile) (a b c d : Fin 4),
    accepted (index (columns p a)) (index (columns p b))
      (index (columns p c)) (index (columns p d))=false := by
  intro p
  cases p <;> decide +kernel

/-- The coherent triple is impossible for primitive coprime odd blocks
with either a corner or an edge omitted. -/
theorem grouped_profile_excluded (p : Profile) {A : Fin 3 → G} (B : Blocks A)
    (σ : Equiv.Perm (Fin 4)) {m x y : ℤ} (distinct : (grid m x y).Injective2)
    (fit : ∀ j, |offset (value A (columns p (σ j)))|=|directions x y j|) : False := by
  let M : Matrix3 := fun j => columns p (σ j)
  let W (j : Fin 4) := value A (M j)
  have F : Physical.Fits W x y := ⟨Or.inl ⟨fit 0,fit 1⟩,Or.inl ⟨fit 2,fit 3⟩⟩
  obtain ⟨nz,sep⟩ := MagicNumbers.magnitudes_of_fits distinct F
  let o := σ.symm (omittedIndex p)
  have C : Coherent M o := (coherent_iff σ o).mpr (σ.apply_symm_apply _)
  by_cases corner : o.val<2
  · exact no_coherent_corner B corner fit nz sep C
  · exact no_coherent_edge B (by omega : 2≤o.val) fit nz C

/-- From the physical words and the kernel of the actual normalized
valuation matrix, with independent signs and arbitrary column order. -/
theorem profile_not_in_kernel (p : Profile) {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))|=
      |directions a b j|)
    (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) :
    signedCoefficient (weights p) σ sg ∉ LinearMap.ker
      (Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).mulVecLin := by
  intro mem
  obtain ⟨A,B,F⟩ := physical_blocks_of_kernel (weights p) (columns p)
    (fun v shape zero => (row_patterns p v).mp ⟨shape,zero⟩)
    he sf prim distinct sq π idx norm bound fit σ sg mem
  exact grouped_profile_excluded p B σ distinct F

#print axioms row_patterns
#print axioms coherent_iff
#print axioms catalogue_rejects
#print axioms grouped_profile_excluded
#print axioms profile_not_in_kernel
end MagicSquareCenter.SquarefreeThreeRowProfiles
