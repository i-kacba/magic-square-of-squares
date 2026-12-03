import MagicSquareResearch.SquarefreeAllTriples
import MagicSquareResearch.CenterPhaseRelationsPhysical

/-! A multiplicative relation on the Gaussian phases of a squarefree primitive
center uses all four opposite pairs, even for independently chosen Gaussian units. -/
namespace MagicSquareCenter.PhaseRelations
open ThreePrimeResidual GlobalQuartet GaussianWords

theorem squarefree_word_torsion_full_support {e : ℕ} {a b : ℤ} (he : 0<e) (sf : Squarefree e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions a b j|)
    (n : Fin 4 → ℤ) (nonzero : n≠0) (torsion : (∏ j, gaussPhase (w j) ^ n j)^4=1) :
    ∀ j, n j≠0 := by
  obtain ⟨π,idx,u,N,B,U,F,sub,_⟩ := physical_word_phase_relations he prim distinct sq w wn fit
  have K : (fun j => (n j:ℚ)) ∈ LinearMap.ker
      (Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).mulVecLin :=
    sub (Submodule.subset_span ⟨n,rfl,torsion⟩)
  have cols (j) : |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j| := by
    rw [←abs_offset_unit_mul (U j),←F,fit]
  have nz : (fun j => (n j:ℚ))≠0 := by
    intro eq
    apply nonzero
    funext j
    have E : (n j:ℚ)=0 := congrFun eq j
    exact_mod_cast E
  intro j eq
  exact (squarefree_kernel_full_support he sf distinct sq π idx N B cols K nz j)
    (by rw [eq,Int.cast_zero])

#print axioms squarefree_word_torsion_full_support
end MagicSquareCenter.PhaseRelations
