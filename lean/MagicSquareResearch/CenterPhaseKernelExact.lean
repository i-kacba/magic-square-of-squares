import MagicSquareResearch.CenterPhaseKernel
import MagicSquareResearch.CenterPhaseRelationsPhysical
import Mathlib.RingTheory.Localization.Integer

/-! Equality between torsion character relations and the kernel of the actual exponent matrix. -/
namespace MagicSquareCenter.PhaseRelations
open ThreePrimeResidual GlobalQuartet
open MagicSquareCenter.GaussianWords (weight)

theorem torsion_span_eq_ker {ι : Type*} [Fintype ι] (r k : ι → ℕ) (π : ι → G)
    (prime : ∀ i, (r i).Prime) (odd : ∀ i, r i%2=1) (distinct : Function.Injective r)
    (N : ∀ i, normZ (π i)=r i) (idx : ι → Fin 4 → ℕ)
    (bound : ∀ i j, idx i j≤2*k i) (pos : ∀ i, 0<k i)
    (u : Fin 4 → G) (units : ∀ j, (u j).norm.natAbs=1) :
    torsionRelations (fun j => u j*columnWords π k idx j) =
      LinearMap.ker (Matrix.of (fun i j => weight (k i) (idx i j))).mulVecLin := by
  let M := Matrix.of (fun i j => weight (k i) (idx i j))
  let T := torsionRelations (fun j => u j*columnWords π k idx j)
  change T=LinearMap.ker M.mulVecLin
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨n,rfl,H⟩
    rw [unit_character_fourth u _ units n] at H
    exact character_relation_mem_ker r k π prime odd distinct N idx bound pos n H
  · intro v hv
    obtain ⟨b,B⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) v
    choose n H using B
    have d : ((b:ℤ):ℚ)≠0 := by
      exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp b.property)
    have E : (fun j => (n j:ℚ))=((b:ℤ):ℚ) • v := by
      funext j
      calc (n j:ℚ) = (b:ℤ) • v j := H j
           _ = _ := by simp [zsmul_eq_mul]
    have nz (i : ι) : π i≠0 := by
      intro z
      have F := N i
      rw [z,show normZ (0:G)=0 by decide] at F
      exact (prime i).ne_zero (by exact_mod_cast F.symm)
    have K : (fun j => (n j:ℚ)) ∈ LinearMap.ker M.mulVecLin := by
      rw [E]
      exact Submodule.smul_mem _ _ hv
    have P := character_one_of_mem_ker π nz k pos idx bound n K
    have lift : (fun j => (n j:ℚ)) ∈ T := by
      apply Submodule.subset_span
      exact ⟨n,rfl,by rw [unit_character_fourth u _ units n,P,one_pow]⟩
    rw [E] at lift
    simpa [smul_smul,d] using T.smul_mem ((b:ℤ):ℚ)⁻¹ lift

#print axioms torsion_span_eq_ker

/-- For the four supplied Gaussian words on one primitive grid, the rational span of
their torsion characters equals the exponent kernel and has dimension at most one. -/
theorem physical_word_kernel_exact {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions a b j|) :
    ∃ (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ) (u : Fin 4 → G),
      (∀ i, normZ (π i)=(i:ℕ)) ∧ (∀ i j, idx i j≤2*e.factorization i) ∧
      (∀ j, (u j).norm.natAbs=1) ∧ (∀ j, w j=u j*columnWords π (fun i => e.factorization i) idx j) ∧
      let M := Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))
      torsionRelations w = LinearMap.ker M.mulVecLin ∧ Module.finrank ℚ (torsionRelations w)≤1 := by
  obtain ⟨π,idx,u,N,B,U,F,_,cap⟩ := physical_word_phase_relations he prim distinct sq w wn fit
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  have odd (i : e.primeFactors) : (i:ℕ)%2=1 := by
    have := primitive_center_prime_mod_four (hp i).1 (hp i).2.1 prim sq
    omega
  have pos (i : e.primeFactors) : 0<e.factorization i :=
    (hp i).1.factorization_pos_of_dvd he.ne' (hp i).2.1
  have E := torsion_span_eq_ker Subtype.val (fun i => e.factorization i) π (fun i => (hp i).1)
    odd Subtype.val_injective N idx B pos u U
  rw [←funext F] at E
  exact ⟨π,idx,u,N,B,U,F,E,E ▸ cap⟩

#print axioms physical_word_kernel_exact
end MagicSquareCenter.PhaseRelations
