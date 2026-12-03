import MagicSquareResearch.CenterValuationRows
import MagicSquareResearch.CenterPhaseRelationsValuations

/-! A rational kernel equation with integer coefficients cancels the canonical phase product. -/
namespace MagicSquareCenter.PhaseRelations
open ThreePrimeResidual GlobalQuartet
open MagicSquareCenter.GaussianWords (weight)

private noncomputable def generatorPhase {z : G} (nz : z≠0) : ℂˣ :=
  Units.mk0 (gaussPhase z) (gaussPhase_ne_zero nz)

private theorem canonical_product {ι : Type*} [Fintype ι] (π : ι → G) (nz : ∀ i, π i≠0)
    (k : ι → ℕ) (idx : ι → Fin 4 → ℕ) (bound : ∀ i j, idx i j≤2*k i) (j : Fin 4) :
    gaussPhase (columnWords π k idx j) =
      ((∏ i, generatorPhase (nz i)^((2:ℤ)*((idx i j:ℤ)-k i)) : ℂˣ):ℂ) := by
  classical
  rw [columnWords,gaussPhase_prod,Units.coe_prod]
  apply Finset.prod_congr rfl
  intro i _
  have E : (2:ℤ)*((idx i j:ℤ)-k i)=(idx i j:ℤ)-(2*k i-idx i j:ℕ) := by
    have := bound i j
    omega
  rw [TwoPrimeCenter.block,gaussPhase_mul,gaussPhase_pow,gaussPhase_pow,gaussPhase_star,E,
    sub_eq_add_neg,zpow_add,zpow_neg,zpow_natCast,zpow_natCast]
  simp [generatorPhase,inv_pow]

/-- Every integer vector in the normalized row kernel gives the exact value one. -/
theorem character_one_of_mem_ker {ι : Type*} [Fintype ι] (π : ι → G) (nz : ∀ i, π i≠0)
    (k : ι → ℕ) (pos : ∀ i, 0<k i) (idx : ι → Fin 4 → ℕ)
    (bound : ∀ i j, idx i j≤2*k i) (n : Fin 4 → ℤ)
    (mem : (fun j => (n j:ℚ)) ∈ LinearMap.ker
      (Matrix.of (fun i j => weight (k i) (idx i j))).mulVecLin) :
    ∏ j, gaussPhase (columnWords π k idx j)^(n j) = 1 := by
  classical
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply] at mem
  have E (i : ι) : ∑ j, 2*((idx i j:ℤ)-k i)*n j=0 := by
    have Q := congrFun mem i
    change (∑ j, weight (k i) (idx i j)*(n j:ℚ))=0 at Q
    have K : (k i:ℚ)≠0 := by exact_mod_cast (pos i).ne'
    have V : (∑ j, 2*((idx i j:ℚ)-k i)*(n j:ℚ))=0 := by
      calc _ = (2*(k i:ℚ))*∑ j, weight (k i) (idx i j)*(n j:ℚ) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro j _
                  unfold weight
                  field_simp [K]
              _ = 0 := by rw [Q,mul_zero]
    exact_mod_cast V
  have P : (∏ j, (∏ i, generatorPhase (nz i)^((2:ℤ)*((idx i j:ℤ)-k i)))^(n j))=1 := by
    simp only [←Finset.prod_zpow,←zpow_mul]
    rw [Finset.prod_comm]
    apply Finset.prod_eq_one
    intro i _
    have S := E i
    rw [Fin.sum_univ_four] at S
    rw [Fin.prod_univ_four,←zpow_add,←zpow_add,←zpow_add,S,zpow_zero]
  simpa only [canonical_product π nz k idx bound,Units.coe_prod,Units.val_zpow_eq_zpow_val,
    Units.val_one] using congrArg (fun z : ℂˣ => (z:ℂ)) P

#print axioms character_one_of_mem_ker
end MagicSquareCenter.PhaseRelations
