import MagicSquareResearch.BinaryDepthPhaseTypes
import MagicSquareResearch.SquarefreeResidualProfiles
import MagicSquareResearch.CornerProgressionPhysical
import MagicSquareResearch.EdgeEdgeProgressionPhysical

/-! The two zero-support cases are excluded by the physical phase relations. -/
namespace MagicSquareCenter.BinaryDepthPhase

open ThreePrimeResidual GaussianWords PhaseRelations GlobalQuartet
open SquarefreeProfileCertificate (profile profiles Profile)
open SquarefreeResidualProfiles (entries signed signed_abs decompose)
open SquarefreeDenseBlocks (polarity)
open SquarefreeDoublePair (coefficient)

private def progressionMask (o h j : Fin 4) : ℤ := if j=o then 0 else if j=h then 2 else 1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem progression_forms (o h : Fin 4) : o≠h → ∀ sg : Fin 4 → Bool,
    (∃ (minus : Bool) (d : Fin 3),
      (fun j => signInt (sg j)*progressionMask o h j) =
        cornerProgressionExponents minus d (sg 0) (sg 1) (sg (if minus then 3 else 2))) ∨
    (∃ (other : Bool) (d : Fin 3),
      (fun j => signInt (sg j)*progressionMask o h j) =
        edgeEdgeProgressionExponents other d (sg 2) (sg 3) (sg (if other then 1 else 0))) := by
  fin_cases o <;> fin_cases h <;> decide +kernel

private theorem progression_eq (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) :
    signed (0,1,1,2) σ sg = fun j =>
      signInt (sg j)*progressionMask (σ.symm 0) (σ.symm 3) j := by
  have lookup (k : Fin 4) : (entries (0,1,1,2) k:ℤ)=
      (if k=0 then 0 else if k=3 then 2 else 1) := by
    fin_cases k <;> decide
  funext j
  have inverse (k : Fin 4) : σ j=k ↔ j=σ.symm k :=
    ⟨fun h => by rw [←h,σ.symm_apply_apply],fun h => by rw [h,σ.apply_symm_apply]⟩
  simp only [signed,lookup,inverse,progressionMask]

private theorem cast_signed (p : Profile) (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool) :
    (fun j => (signed p σ sg j:ℚ))=fun j => polarity (sg j)*(entries p (σ j):ℚ) := by
  funext j
  unfold signed
  push_cast
  cases sg j <;> simp [signInt,polarity]

/-- At every binary primitive center, rank three forces a signed 1122
relation on the four original words. -/
theorem physical_double_pair {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (binary : BinaryIndices e idx) (rank : (valuationMatrix e idx).rank≤3) :
    (valuationMatrix e idx).rank=3 ∧ ∃ (σ : Equiv.Perm (Fin 4)) (sg : Fin 4 → Bool),
      coefficient σ sg∈LinearMap.ker (valuationMatrix e idx).mulVecLin := by
  obtain ⟨rk,c,cn,K,listed⟩ := physical_binary_profiles he prim distinct sq π idx norm bound fit binary rank
  obtain ⟨g,σ,sg,gp,E⟩ := decompose c cn
  let p := profile c
  let n := signed p σ sg
  have scale : (fun j => (c j:ℚ))=(g:ℚ) • (fun j => (n j:ℚ)) := by
    funext j
    change (c j:ℚ)=(g:ℚ)*(n j:ℚ)
    exact_mod_cast E j
  have gn : (g:ℚ)≠0 := by exact_mod_cast gp.ne'
  rw [scale] at K
  have H := ((LinearMap.ker (valuationMatrix e idx).mulVecLin).smul_mem_iff gn).mp K
  have casesP : p=(0,1,1,1) ∨ p=(0,1,1,2) ∨ p=(1,1,2,2) ∨
      (p=(1,1,1,1) ∨ p=(1,1,1,2) ∨ p=(1,1,2,3) ∨ p=(1,2,2,3) ∨ p=(1,2,3,4)) := by
    change p∈profiles at listed
    simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at listed
    tauto
  refine ⟨rk,σ,sg,?_⟩
  rcases casesP with h|h|h|h
  · have small (j : Fin 4) : |n j|≤1 := by
      have m (k : Fin 4) : entries (0,1,1,1) k≤1 := by fin_cases k <;> decide
      rw [←Int.natCast_natAbs,signed_abs,h]
      exact_mod_cast m (σ j)
    have nn : n≠0 := by
      intro z
      apply cn
      funext j
      rw [E]
      change (g:ℤ)*n j=0
      rw [z,Pi.zero_apply,mul_zero]
    exact (signed_exponents_not_in_kernel he distinct sq π idx norm bound fit n small nn H).elim
  · have nform : n=fun j => signInt (sg j)*progressionMask (σ.symm 0) (σ.symm 3) j := by
      dsimp only [n]
      rw [h,progression_eq]
    rcases progression_forms (σ.symm 0) (σ.symm 3) (σ.symm.injective.ne (by decide)) sg
      with ⟨m,d,D⟩ | ⟨o,d,D⟩
    · rw [nform,D] at H
      exact (corner_progression_not_in_kernel he distinct π idx norm bound fit m d _ _ _ H).elim
    · rw [nform,D] at H
      exact (edge_edge_progression_not_in_kernel he distinct π idx norm bound fit o d _ _ _ H).elim
  · have eq : (fun j => (n j:ℚ))=coefficient σ sg := by
      have lookup (k : Fin 4) : (entries (1,1,2,2) k:ℚ)=SquarefreeDoublePair.profile k := by
        fin_cases k <;> decide
      unfold coefficient
      simp only [n,h,cast_signed,lookup]
    exact eq ▸ H
  · have H' := cast_signed p σ sg ▸ H
    exact (exclude_small_profiles he prim distinct sq π idx norm bound fit binary p h σ sg H').elim

#print axioms physical_double_pair
end MagicSquareCenter.BinaryDepthPhase

