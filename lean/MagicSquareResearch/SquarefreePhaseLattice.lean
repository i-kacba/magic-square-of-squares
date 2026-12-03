import MagicSquareResearch.SquarefreeResidualProfiles
import MagicSquareResearch.CenterPhaseKernelExact

/-! Integer torsion relations of the four supplied Gaussian words on a primitive
squarefree grid form either zero or the multiples of one signed permutation of 1122. -/
namespace MagicSquareCenter.PhaseRelations
open ThreePrimeResidual GlobalQuartet GaussianWords SquarefreeResidualProfiles

private theorem multiples_at_unit (S : Submodule ℚ (Fin 4 → ℚ)) (dim : Module.finrank ℚ S≤1)
    (v : Fin 4 → ℤ) (V : (fun j => (v j:ℚ))∈S) (i : Fin 4) (unit : v i=1 ∨ v i= -1)
    (n : Fin 4 → ℤ) :
    (fun j => (n j:ℚ))∈S ↔ ∃ z : ℤ, ∀ j, n j=z*v j := by
  let u := fun j => (v j:ℚ)
  have nonzero : u≠0 := by
    intro eq
    have H : (v i:ℚ)=0 := congrFun eq i
    rcases unit with h|h <;> simp [h] at H
  have E : Submodule.span ℚ {u}=S := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem u S).mpr V) (by rwa [finrank_span_singleton nonzero])
  constructor
  · intro N
    rw [←E] at N
    obtain ⟨q,H⟩ := Submodule.mem_span_singleton.mp N
    have val (j) : q*(v j:ℚ)=(n j:ℚ) := congrFun H j
    have ref := val i
    rcases unit with h|h
    · have eq : q=(n i:ℚ) := by simpa [h] using ref
      refine ⟨n i,fun j => ?_⟩
      exact_mod_cast (eq ▸ (val j).symm)
    · have eq : q= -(n i:ℚ) := by
        simp [h] at ref
        linarith only [ref]
      refine ⟨-n i,fun j => ?_⟩
      exact_mod_cast (eq ▸ (val j).symm)
  · rintro ⟨z,H⟩
    have eq : (fun j => (n j:ℚ))=(z:ℚ) • u := by
      funext j
      change (n j:ℚ)=(z:ℚ)*(v j:ℚ)
      exact_mod_cast H j
    rw [eq]
    exact S.smul_mem _ V

theorem squarefree_word_phase_lattice {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions a b j|) :
    (∀ n : Fin 4 → ℤ, (∏ j, gaussPhase (w j)^n j)^4=1 ↔ n=0) ∨
    ∃ (σ : Equiv.Perm (Fin 4)) (s : Fin 4 → Bool), ∀ n : Fin 4 → ℤ,
      (∏ j, gaussPhase (w j)^n j)^4=1 ↔ ∃ z : ℤ, ∀ j, n j=z*signed (1,1,2,2) σ s j := by
  obtain ⟨π,idx,u,N,B,U,F,sub,dim⟩ := physical_word_phase_relations he prim distinct sq w wn fit
  let M := valuationMatrix e idx
  let S := LinearMap.ker M.mulVecLin
  have cols (j) : |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j| := by
    rw [←abs_offset_unit_mul (U j),←F,fit]
  have iff_mem (n : Fin 4 → ℤ) : (∏ j, gaussPhase (w j)^n j)^4=1 ↔ (fun j => (n j:ℚ))∈S := by
    refine ⟨fun T => sub (Submodule.subset_span ⟨n,rfl,T⟩),fun K => ?_⟩
    have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
    have pos (i : e.primeFactors) := (hp i).1.factorization_pos_of_dvd he.ne' (hp i).2.1
    have nz (i : e.primeFactors) := (gaussian_prime_of_norm (hp i).1 (N i)).ne_zero
    have one := character_one_of_mem_ker π nz _ pos idx B n K
    simp only [F,unit_character_fourth u _ U n,one,one_pow]
  by_cases rank : M.rank≤3
  · obtain ⟨_,c,cn,K,_,P,_⟩ := physical_squarefree_residual_profiles he sf prim distinct sq π idx N B cols rank
    obtain ⟨g,σ,s,positive,H⟩ := (profile_1122_iff cn).mp P
    let v := signed (1,1,2,2) σ s
    have scaled : (fun j => (c j:ℚ))=(g:ℚ) • (fun j => (v j:ℚ)) := by
      funext j
      change (c j:ℚ)=(g:ℚ)*(v j:ℚ)
      exact_mod_cast H j
    have V : (fun j => (v j:ℚ))∈S := by
      rw [scaled] at K
      exact (S.smul_mem_iff (by exact_mod_cast positive.ne' : (g:ℚ)≠0)).mp K
    have unit : v (σ.symm 0)=1 ∨ v (σ.symm 0)= -1 := by
      cases h : s (σ.symm 0) <;> simp [v,signed,entries,signInt,h]
    exact Or.inr ⟨σ,s,fun n => (iff_mem n).trans (multiples_at_unit S dim v V _ unit n)⟩
  · have H := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    change M.rank+Module.finrank ℚ S=Module.finrank ℚ (Fin 4 → ℚ) at H
    rw [Module.finrank_pi,Fintype.card_fin] at H
    have bot : S=⊥ := Submodule.finrank_eq_zero.mp (by omega)
    left
    intro n
    rw [iff_mem,bot,Submodule.mem_bot]
    constructor
    · contrapose!
      exact cast_ne_zero
    · rintro rfl
      funext j
      change ((0:ℤ):ℚ)=0
      exact Int.cast_zero

#print axioms squarefree_word_phase_lattice
end MagicSquareCenter.PhaseRelations
