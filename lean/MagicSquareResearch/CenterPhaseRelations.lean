import MagicSquareResearch.CenterPhaseRelationsCharacters
import MagicSquareResearch.CenterRankThree
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The torsion characters lie in the same one-dimensional kernel as
the normalized valuation relations of the physical words. -/
namespace MagicSquareCenter.PhaseRelations

open ThreePrimeResidual GlobalQuartet Module
open MagicSquareCenter.GaussianWords (weight rank_of_physical_words)

theorem character_relation_mem_ker {ι : Type*} [Fintype ι] (r k : ι → ℕ) (π : ι → G)
    (prime : ∀ i, (r i).Prime) (odd : ∀ i, r i%2=1) (distinct : Function.Injective r)
    (N : ∀ i, normZ (π i)=r i) (idx : ι → Fin 4 → ℕ)
    (bound : ∀ i j, idx i j≤2*k i) (kpos : ∀ i, 0<k i) (n : Fin 4 → ℤ)
    (torsion : (∏ j, gaussPhase (columnWords π k idx j)^(n j))^4=1) :
    let M := Matrix.of (fun i j => weight (k i) (idx i j))
    (fun j => (n j:ℚ)) ∈ LinearMap.ker M.mulVecLin := by
  dsimp only
  rw [LinearMap.mem_ker,Matrix.mulVecLin_apply]
  funext i
  change (∑ j, weight (k i) (idx i j)*(n j:ℚ))=0
  have P := gaussian_prime_of_norm (prime i) (N i)
  have Z := character_exponent_zero P (columnWords π k idx)
    (columnWords_ne_zero r k π prime N idx) n torsion
  simp only [word_phase_exponent r k π prime odd distinct N idx bound i] at Z
  have zero : (∑ j, (n j:ℚ)*(2*((idx i j:ℚ)-k i)))=0 := by exact_mod_cast Z
  have K : (k i:ℚ)≠0 := by exact_mod_cast (kpos i).ne'
  apply mul_left_cancel₀ (mul_ne_zero (show (2:ℚ)≠0 by decide) K)
  rw [mul_zero,Finset.mul_sum,←zero]
  apply Finset.sum_congr rfl
  intro j _
  unfold weight
  field_simp [K]

set_option maxHeartbeats 800000 in
/-- A torsion character of the actual Gaussian column factors annihilates
all rows of the normalized exponent matrix of the primitive grid. -/
theorem physical_relation_mem_ker {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (n : Fin 4 → ℤ) (torsion :
      (∏ j, gaussPhase (columnWords π (fun i => e.factorization i) idx j)^(n j))^4=1) :
    let M := Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))
    (fun j => (n j:ℚ)) ∈ LinearMap.ker M.mulVecLin := by
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  have odd (i : e.primeFactors) : (i:ℕ)%2=1 := by
    have := primitive_center_prime_mod_four (hp i).1 (hp i).2.1 prim sq
    omega
  have kpos (i : e.primeFactors) : 0<e.factorization i :=
    (hp i).1.factorization_pos_of_dvd he.ne' (hp i).2.1
  dsimp only
  exact character_relation_mem_ker (ι := e.primeFactors) (fun i => (i:ℕ))
    (fun i => e.factorization i) π (fun i => (hp i).1) odd Subtype.val_injective
    norm idx bound kpos n torsion

theorem physical_unit_relation_mem_ker {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (u : Fin 4 → G) (units : ∀ j, (u j).norm.natAbs=1)
    (n : Fin 4 → ℤ) (torsion :
      (∏ j, gaussPhase (u j*columnWords π (fun i => e.factorization i) idx j)^(n j))^4=1) :
    let M := Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))
    (fun j => (n j:ℚ)) ∈ LinearMap.ker M.mulVecLin := by
  apply physical_relation_mem_ker he prim sq π idx norm bound n
  rw [←unit_character_fourth u _ units n]
  exact torsion

theorem physical_phase_relation_bound {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|) :
    let M := Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))
    finrank ℚ (LinearMap.ker M.mulVecLin)≤1 := by
  let M := Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))
  change finrank ℚ (LinearMap.ker M.mulVecLin)≤1
  have rank : 3≤M.rank := rank_of_physical_words he prim distinct sq π idx norm bound fit
  have H := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  change M.rank+finrank ℚ (LinearMap.ker M.mulVecLin)=finrank ℚ (Fin 4 → ℚ) at H
  rw [Module.finrank_pi,Fintype.card_fin] at H
  omega

/-- The rational span of all integer characters whose phase product lies
in the fourth roots of unity. -/
def torsionRelations (w : Fin 4 → G) : Submodule ℚ (Fin 4 → ℚ) :=
  Submodule.span ℚ {v | ∃ n : Fin 4 → ℤ, v=(fun j => (n j:ℚ)) ∧
    (∏ j, gaussPhase (w j)^(n j))^4=1}

/-- The bound also applies to the actual opposite-pair words when the unit
multipliers in the Gaussian factorization are retained. -/
theorem physical_torsion_span_bound {e : ℕ} {a b : ℤ} (he : 0<e)
    (prim : Primitive (grid ((e:ℤ)^2) a b)) (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) a b i j))
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (norm : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (u : Fin 4 → G) (units : ∀ j, (u j).norm.natAbs=1) :
    finrank ℚ (torsionRelations (fun j => u j*columnWords π (fun i => e.factorization i) idx j))≤1 := by
  let M := Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))
  have sub : torsionRelations (fun j => u j*columnWords π (fun i => e.factorization i) idx j) ≤
      LinearMap.ker M.mulVecLin := by
    apply Submodule.span_le.mpr
    rintro v ⟨n,rfl,torsion⟩
    exact physical_unit_relation_mem_ker he prim sq π idx norm bound u units n torsion
  exact (Submodule.finrank_mono sub).trans
    (physical_phase_relation_bound he prim distinct sq π idx norm bound fit)

#print axioms physical_relation_mem_ker
#print axioms physical_unit_relation_mem_ker
#print axioms physical_phase_relation_bound
#print axioms physical_torsion_span_bound
end MagicSquareCenter.PhaseRelations
