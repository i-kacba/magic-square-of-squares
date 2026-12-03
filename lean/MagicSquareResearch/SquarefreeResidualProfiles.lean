import MagicSquareResearch.SquarefreeResidualProfilesNormalization
import MagicSquareResearch.SquarefreeAllTriples
import MagicSquareResearch.SquareOrthantProfile
import MagicSquareResearch.SquarefreeThreeRowProfiles

/-! The only remaining normalized profile at a squarefree center of rank three. -/
namespace SquarefreeResidualProfiles

open SquarefreeProfileCertificate

theorem profile_1122_iff {c : Fin 4 → ℤ} (ne : c≠0) :
    profile c=(1,1,2,2) ↔ ∃ (g : ℕ) (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool),
      0<g ∧ ∀ j, c j=(g:ℤ)*signed (1,1,2,2) σ s j := by
  apply profile_eq_iff ne
  · change ∀ i j : Fin 4, i≤j → entries (1,1,2,2) i≤entries (1,1,2,2) j
    decide +kernel
  · decide +kernel

end SquarefreeResidualProfiles

namespace MagicSquareCenter.GaussianWords

open ThreePrimeResidual MagicSquares.Witness
open SquarefreeProfileCertificate (profile profiles Profile)
open SquarefreeResidualProfiles

private theorem cast_signed_eq {p : Profile} {w : Fin 4 → ℚ}
    (W : ∀ j, (entries p j:ℚ)=w j) (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool) :
    (fun j => (signed p σ s j:ℚ))=SquarefreeDenseBlocks.signedCoefficient w σ s := by
  funext j
  unfold signed SquarefreeDenseBlocks.signedCoefficient
  push_cast
  rw [W]
  cases s j <;> simp [GlobalQuartet.signInt,SquarefreeDenseBlocks.polarity]

private theorem remaining_profile {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (PhaseRelations.columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (c : Fin 4 → ℤ) (ne : c≠0)
    (K : (fun j => (c j:ℚ))∈LinearMap.ker (valuationMatrix e idx).mulVecLin)
    (listed : profile c∈profiles) : profile c=(1,1,2,2) := by
  obtain ⟨g,σ,s,gp,E⟩ := decompose c ne
  let M := valuationMatrix e idx
  let n := signed (profile c) σ s
  have n0 : n≠0 := by
    intro z
    apply ne
    funext j
    change c j=0
    rw [E]
    change (g:ℤ)*n j=0
    rw [z,Pi.zero_apply,mul_zero]
  have gq : (g:ℚ)≠0 := by exact_mod_cast gp.ne'
  have scaled : (fun j => (c j:ℚ))=(g:ℚ) • (fun j => (n j:ℚ)) := by
    funext j
    change (c j:ℚ)=(g:ℚ)*(n j:ℚ)
    exact_mod_cast E j
  have nK : (fun j => (n j:ℚ))∈LinearMap.ker M.mulVecLin := by
    rw [scaled] at K
    exact ((LinearMap.ker M.mulVecLin).smul_mem_iff gq).mp K
  have mag (j) : |n j|=(entries (profile c) (σ j):ℤ) := by
    dsimp only [n]
    rw [←Int.natCast_natAbs,signed_abs]
  have no_zero (Z : entries (profile c) 0=0) : False := by
    have H := squarefree_kernel_full_support he sf distinct sq π idx norm bound fit nK
      (cast_ne_zero n0) (σ.symm 0)
    have z : n (σ.symm 0)=0 := abs_eq_zero.mp (by rw [mag,σ.apply_symm_apply,Z,Nat.cast_zero])
    exact H (by exact_mod_cast z)
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with h|h|h|h|h|h|h|h
  · exact (no_zero (by rw [h]; decide)).elim
  · exact (no_zero (by rw [h]; decide)).elim
  · have one (j : Fin 4) : entries (1,1,1,1) j=1 := by fin_cases j <;> decide
    have small (j) : |n j|≤1 := by rw [mag,h,one]; decide
    exact (PhaseRelations.signed_exponents_not_in_kernel he distinct sq π idx norm bound fit n small n0 nK).elim
  · let heavy := σ.symm 3
    have values (j : Fin 4) : entries (1,1,1,2) j=if j=3 then 2 else 1 := by fin_cases j <;> decide
    have H (j) : |n j|=if j=heavy then 2 else 1 := by
      have eq : σ j=3 ↔ j=heavy := ⟨fun z => by simpa [heavy] using congrArg σ.symm z,
        fun z => by rw [z]; exact σ.apply_symm_apply 3⟩
      rw [mag,h,values]
      by_cases z : j=heavy
      · rw [if_pos (eq.mpr z),if_pos z]
        norm_num
      · rw [if_neg (fun x => z (eq.mp x)),if_neg z]
        norm_num
    exact (SquareOrthant.physical_profile_1112_not_in_kernel he prim distinct sq sf π idx norm bound fit heavy n H nK).elim
  · exact h
  · have H : (fun j => (n j:ℚ))=SquarefreeDenseBlocks.signedCoefficient
        (SquarefreeThreeRowProfiles.weights .oneOneTwoThree) σ s := by
      dsimp only [n]
      rw [h]
      apply cast_signed_eq
      intro j
      fin_cases j <;> decide
    rw [H] at nK
    exact (SquarefreeThreeRowProfiles.profile_not_in_kernel .oneOneTwoThree
      he sf prim distinct sq π idx norm bound fit σ s nK).elim
  · have H : (fun j => (n j:ℚ))=SquarefreeDenseBlocks.signedCoefficient
        (SquarefreeThreeRowProfiles.weights .oneTwoTwoThree) σ s := by
      dsimp only [n]
      rw [h]
      apply cast_signed_eq
      intro j
      fin_cases j <;> decide
    rw [H] at nK
    exact (SquarefreeThreeRowProfiles.profile_not_in_kernel .oneTwoTwoThree
      he sf prim distinct sq π idx norm bound fit σ s nK).elim
  · have H : (fun j => (n j:ℚ))=SquarefreeDenseBlocks.coefficient σ s := by
      dsimp only [n]
      rw [h]
      apply cast_signed_eq
      intro j
      fin_cases j <;> norm_num [entries,SquarefreeDenseBlocks.profile]
    rw [H] at nK
    exact (SquarefreeDenseBlocks.profile_not_in_kernel he sf prim distinct sq π idx norm bound fit σ s nK).elim

/-- A nonzero normal of the actual matrix and its unique normalized profile.
The equality for every other nonzero integer normal concerns the same words. -/
abbrev SquarefreeResidualKernel (e : ℕ) (idx : e.primeFactors → Fin 4 → ℕ) : Prop :=
  ∃ c : Fin 4 → ℤ, c≠0 ∧
    (fun j => (c j:ℚ)) ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin ∧
    (∀ i, ∑ j, clearedWeight e idx i j*c j=0) ∧ profile c=(1,1,2,2) ∧
    ∀ d : Fin 4 → ℤ, d≠0 → (fun j => (d j:ℚ)) ∈ LinearMap.ker (valuationMatrix e idx).mulVecLin →
      profile d=profile c

theorem physical_squarefree_residual_profiles {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))|=
      |directions a b j|)
    (rank : (valuationMatrix e idx).rank≤3) :
    (valuationMatrix e idx).rank=3 ∧ SquarefreeResidualKernel e idx := by
  have low := rank_of_physical_words he prim distinct sq π idx norm bound fit
  obtain ⟨c,ne,K,rows,listed⟩ := physical_squarefree_profiles he prim distinct sq π idx norm bound fit rank sf
  have rankEq : (valuationMatrix e idx).rank=3 := le_antisymm rank low
  have dim : Module.finrank ℚ (LinearMap.ker (valuationMatrix e idx).mulVecLin)≤1 := by
    have H := LinearMap.finrank_range_add_finrank_ker (valuationMatrix e idx).mulVecLin
    change (valuationMatrix e idx).rank+Module.finrank ℚ (LinearMap.ker (valuationMatrix e idx).mulVecLin)=
      Module.finrank ℚ (Fin 4 → ℚ) at H
    rw [rankEq,Module.finrank_pi,Fintype.card_fin] at H
    omega
  exact ⟨rankEq,c,ne,K,rows,
    remaining_profile he sf prim distinct sq π idx norm bound fit c ne K listed,
    fun d dn D => profile_eq_of_mem_line dim ne dn K D⟩

/-- For any primitive squarefree center, the physical words have rank four,
or rank three with profile 1122 for every nonzero integer normal. -/
theorem primitive_grid_squarefree_residual_profiles {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j)) (sf : Squarefree e) :
    ∃ (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ),
      (∀ i, normZ (π i)=(i:ℕ)) ∧ (∀ i j, idx i j≤2*e.factorization i) ∧
      (∀ j, |offset (∏ i, TwoPrimeCenter.block (π i) (e.factorization i) (idx i j))|=|directions a b j|) ∧
      ((valuationMatrix e idx).rank=4 ∨ (valuationMatrix e idx).rank=3 ∧ SquarefreeResidualKernel e idx) := by
  obtain ⟨π,idx,norm,bound,fit⟩ := physical_words he prim sq
  refine ⟨π,idx,norm,bound,fit,?_⟩
  rcases le_or_gt (valuationMatrix e idx).rank 3 with rank|rank
  · exact Or.inr (physical_squarefree_residual_profiles he sf prim distinct sq π idx norm bound fit rank)
  · have high := (valuationMatrix e idx).rank_le_card_width
    simp only [Fintype.card_fin] at high
    exact Or.inl (by omega)

#print axioms SquarefreeResidualProfiles.profile_1122_iff
#print axioms physical_squarefree_residual_profiles
#print axioms primitive_grid_squarefree_residual_profiles
end MagicSquareCenter.GaussianWords
