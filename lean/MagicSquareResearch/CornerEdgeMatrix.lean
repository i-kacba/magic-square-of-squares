import MagicSquareResearch.CornerEdgePhysical
import MagicSquareResearch.CenterPhaseKernel

/-! A test on the exponent columns alone, for both edges and every orientation. -/
namespace MagicSquareCenter.PhaseRelations
open ThreePrimeResidual GlobalQuartet
open MagicSquareCenter.GaussianWords (weight)

theorem columnWords_norm {e : ℕ} (he : 0<e) (π : e.primeFactors → G)
    (idx : e.primeFactors → Fin 4 → ℕ) (N : ∀ i, normZ (π i)=(i:ℕ))
    (bound : ∀ i j, idx i j ≤ 2*e.factorization i) (j : Fin 4) :
    (columnWords π (fun i => e.factorization i) idx j).norm.natAbs=e^2 := by
  let f (i : e.primeFactors) := TwoPrimeCenter.block (π i) (e.factorization i) (idx i j)
  have P := map_prod (Zsqrtd.normMonoidHom (d := -1)) f Finset.univ
  change (∏ i, f i).norm=∏ i, (f i).norm at P
  have B (i : e.primeFactors) : (f i).norm=(i:ℕ)^(2*e.factorization i) := by
    simpa only [←normZ_eq, Nat.cast_pow] using TwoPrimeCenter.block_norm (N i) (e.factorization i) (bound i j)
  change (∏ i, f i).norm.natAbs=e^2
  rw [P]
  have E : e^2=∏ i : e.primeFactors, (i:ℕ)^(2*e.factorization i) := by
    calc e^2 = (∏ i : e.primeFactors, (i:ℕ)^(e.factorization i))^2 :=
               congrArg (·^2) (Nat.prod_primeFactors_coe_pow_factorization he.ne')
         _ = _ := by simp only [←Finset.prod_pow,←pow_mul,Nat.mul_comm]
  have C : (∏ i, (f i).norm)=(e^2:ℕ) := by
    rw [E,Nat.cast_prod]
    exact Finset.prod_congr rfl (fun i _ => by simpa only [Nat.cast_pow] using B i)
  rw [C,Int.natAbs_natCast]

/-- In a physical Gaussian encoding the two corner columns and either edge
cannot have a signed sum of zero. The other edge has coefficient zero. -/
theorem corner_edge_not_in_kernel {e : ℕ} {a b : ℤ} (he : 0<e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (N : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (minus sa sb sc : Bool) :
    (fun j => (cornerEdgeExponents minus sa sb sc j:ℚ)) ∉ LinearMap.ker
      (Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).mulVecLin := by
  intro K
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  have pos (i : e.primeFactors) : 0<e.factorization i :=
    (hp i).1.factorization_pos_of_dvd he.ne' (hp i).2.1
  have nz (i : e.primeFactors) : π i≠0 := by
    intro z
    have Q := N i
    rw [z,show normZ (0:G)=0 by decide] at Q
    exact (hp i).1.ne_zero (by exact_mod_cast Q.symm)
  exact (grid_word_corner_edge he distinct _ (columnWords_norm he π idx N bound) fit minus sa sb sc).1
    (character_one_of_mem_ker π nz _ pos idx bound _ K)

#print axioms columnWords_norm
#print axioms corner_edge_not_in_kernel
end MagicSquareCenter.PhaseRelations
