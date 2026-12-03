import MagicSquareResearch.CenterPhaseRelations

/-! Factor an arbitrary quartet realizing the four opposite directions of
a primitive grid, retaining the units that occur in the actual words. -/
namespace MagicSquareCenter.PhaseRelations

open ThreePrimeResidual GlobalQuartet Module
open MagicSquareCenter.GaussianWords (factor_word weight)

theorem abs_offset_unit_mul {u : G} (U : u.norm.natAbs=1) (w : G) :
    |offset (u*w)|=|offset w| := by
  have E := gaussPhase_eq_normalized_square (by decide : 0<1)
    (by simpa using U : u.norm.natAbs=1^2)
  have sign := unit_phase_sign U
  rw [E] at sign
  simp only [Nat.cast_one,div_one] at sign
  have unit : u^2=1 ∨ u^2= -1 := by
    rcases sign with s|s
    · exact Or.inl (GaussianInt.toComplex_injective (by simpa using s))
    · exact Or.inr (GaussianInt.toComplex_injective (by simpa using s))
  rcases unit with s|s <;> simp [offset,mul_pow,s]

/-- Every quartet of Gaussian representatives of the four physical directions
has a common prime factorization whose normalized rows annihilate all torsion
characters of the original quartet. -/
theorem physical_word_phase_relations {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions a b j|) :
    ∃ (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ) (u : Fin 4 → G),
      (∀ i, normZ (π i)=(i:ℕ)) ∧ (∀ i j, idx i j≤2*e.factorization i) ∧
      (∀ j, (u j).norm.natAbs=1) ∧
      (∀ j, w j=u j*columnWords π (fun i => e.factorization i) idx j) ∧
      let M := Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))
      torsionRelations w ≤ LinearMap.ker M.mulVecLin ∧
        finrank ℚ (LinearMap.ker M.mulVecLin)≤1 := by
  classical
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  choose π norm using fun i : e.primeFactors => gaussian_factor_exists i (hp i).1
    (primitive_center_prime_mod_four (hp i).1 (hp i).2.1 prim sq)
  have N : e^2=∏ i : e.primeFactors, (i:ℕ)^(2*e.factorization i) := by
    calc e^2 = (∏ i : e.primeFactors, (i:ℕ)^(e.factorization i))^2 :=
          congrArg (·^2) (Nat.prod_primeFactors_coe_pow_factorization he.ne')
         _ = _ := by simp only [←Finset.prod_pow,←pow_mul,Nat.mul_comm]
  choose t u B U E using fun j => factor_word (fun i : e.primeFactors => (i:ℕ))
    (fun i => e.factorization i) Subtype.val_injective π (fun i => (hp i).1) norm
    Finset.univ (w j) ((wn j).trans N)
  let idx (i : e.primeFactors) (j : Fin 4) := t j i
  have bound (i : e.primeFactors) (j : Fin 4) : idx i j≤2*e.factorization i :=
    B j i (Finset.mem_univ _)
  have normZπ (i : e.primeFactors) : normZ (π i)=(i:ℕ) := by
    simpa only [normZ_eq,GaussianInt.abs_natCast_norm] using congrArg (fun n : ℕ => (n:ℤ)) (norm i)
  have word_eq (j : Fin 4) : w j=u j*columnWords π (fun i => e.factorization i) idx j := E j
  have cols_fit (j : Fin 4) :
      |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j| := by
    rw [←abs_offset_unit_mul (U j),←word_eq,fit]
  refine ⟨π,idx,u,normZπ,bound,U,word_eq,?_,physical_phase_relation_bound he prim distinct sq
    π idx normZπ bound cols_fit⟩
  apply Submodule.span_le.mpr
  rintro v ⟨n,rfl,torsion⟩
  simp only [word_eq] at torsion
  exact physical_unit_relation_mem_ker he prim sq π idx normZπ bound u U n torsion

theorem physical_word_torsion_span_bound {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (w : Fin 4 → G) (wn : ∀ j, (w j).norm.natAbs=e^2)
    (fit : ∀ j, |offset (w j)|=|directions a b j|) :
    finrank ℚ (torsionRelations w)≤1 := by
  obtain ⟨π,idx,u,norm,bound,units,eq,inclusion,dim⟩ :=
    physical_word_phase_relations he prim distinct sq w wn fit
  exact (Submodule.finrank_mono inclusion).trans dim

#print axioms physical_word_phase_relations
#print axioms physical_word_torsion_span_bound
end MagicSquareCenter.PhaseRelations
