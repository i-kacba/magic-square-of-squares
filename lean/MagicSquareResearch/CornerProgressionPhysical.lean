import MagicSquareResearch.CornerProgression
import MagicSquareResearch.CornerEdgeMatrix

/-! The projected progression obstruction for the physical Gaussian words and
their normalized valuation columns. -/
namespace GlobalQuartet
open ThreePrimeResidual MagicSquareCenter

def cornerProgressionCoeff (doubled i : Fin 3) (s : Bool) : ℤ :=
  signInt s * ((if doubled=i then (2:ℕ) else 1):ℤ)

/-- The chosen three columns are the two corners and the indicated edge.
The doubled index is relative to that ordered triple. -/
def cornerProgressionExponents (minus : Bool) (doubled : Fin 3) (sa sb sc : Bool) : Fin 4 → ℤ :=
  ![cornerProgressionCoeff doubled 0 sa, cornerProgressionCoeff doubled 1 sb,
    if minus then 0 else cornerProgressionCoeff doubled 2 sc,
    if minus then cornerProgressionCoeff doubled 2 sc else 0]

theorem projected_signed_corner_progression {z : Fin 4 → ℂˣ} {a b : ℚ}
    (P : ∀ j, Projects (z j) (![a,b,a+b,a-b] j))
    (nz : ∀ j : Fin 4, (![a,b,a+b,a-b] j)≠0)
    (minus : Bool) (doubled : Fin 3) (sa sb sc : Bool) :
    (∏ j, z j ^ cornerProgressionExponents minus doubled sa sb sc j) ≠ 1 ∧
    (∏ j, z j ^ cornerProgressionExponents minus doubled sa sb sc j) ≠ -1 := by
  let f (j : Fin 4) (s : Bool) := if s then z j else (z j)⁻¹
  have good (j : Fin 4) (s : Bool) : Projects (f j s) (![a,b,a+b,a-b] j) := by
    cases s <;> first | exact P j | exact inverse_projects (P j)
  have ex (j : Fin 4) (i : Fin 3) (s : Bool) :
      z j ^ cornerProgressionCoeff doubled i s=f j s ^ (if doubled=i then (2:ℕ) else 1) := by
    have orient : z j ^ signInt s = f j s := by cases s <;> simp [f,signInt]
    rw [cornerProgressionCoeff,zpow_mul,orient]
    by_cases D : doubled=i
    · simpa only [if_pos D] using (zpow_natCast (f j s) 2)
    · simp [D]
  cases minus
  · have H := projected_corner_progression (good 0 sa) (good 1 sb) false (good 2 sc)
      (nz 0) (nz 1) (nz 2) doubled
    simpa [Fin.prod_univ_four,cornerProgressionExponents,ex] using H
  · have C : Projects (f 3 sc) (a + (if true then -b else b)) := by
      simpa [sub_eq_add_neg] using good 3 sc
    have N : a+(if true then -b else b)≠0 := by simpa [sub_eq_add_neg] using nz 3
    have H := projected_corner_progression (good 0 sa) (good 1 sb) true C
      (nz 0) (nz 1) N doubled
    simpa [Fin.prod_univ_four,cornerProgressionExponents,ex] using H

/-- Gaussian phases realizing the actual four directions of a distinct grid. -/
theorem grid_word_corner_progression {e : ℕ} {a b : ℤ} (he : 0<e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2) (w : Fin 4 → GaussianInt)
    (norm : ∀ j, (w j).norm.natAbs=e^2) (fit : ∀ j, |offset (w j)|=|directions a b j|)
    (minus : Bool) (doubled : Fin 3) (sa sb sc : Bool) :
    (∏ j, gaussPhase (w j) ^ cornerProgressionExponents minus doubled sa sb sc j) ≠ 1 ∧
    (∏ j, gaussPhase (w j) ^ cornerProgressionExponents minus doubled sa sb sc j) ≠ -1 := by
  classical
  have nonzero (j : Fin 4) : w j≠0 := by
    intro N
    exact (pow_ne_zero 2 he.ne') (by simpa [N] using (norm j).symm)
  let z (j : Fin 4) : ℂˣ := Units.mk0 _ (gaussPhase_ne_zero (nonzero j))
  let x := (a:ℚ)/(e:ℚ)^2
  let y := (b:ℚ)/(e:ℚ)^2
  have Q (j : Fin 4) : ((directions a b j:ℤ):ℚ)/(e:ℚ)^2=(![x,y,x+y,x-y] j) := by
    fin_cases j <;> simp [x,y,directions,add_div,sub_div]
  have F : Physical.Fits w a b := ⟨Or.inl ⟨fit 0,fit 1⟩,Or.inl ⟨fit 2,fit 3⟩⟩
  have n := (MagicNumbers.magnitudes_of_fits distinct F).1
  have nd (j : Fin 4) : (![x,y,x+y,x-y] j)≠0 := by
    have N : directions a b j≠0 := by
      intro eq
      exact n j (abs_eq_zero.mp (by rw [fit,eq,abs_zero]))
    rw [←Q]
    exact div_ne_zero (by exact_mod_cast N) (by positivity)
  have P (j : Fin 4) : Projects (z j) (![x,y,x+y,x-y] j) := by
    have O : (w j*w j).im=offset (w j) := by simp [offset,pow_two]
    have B : Projects (z j) ((offset (w j):ℚ)/(e:ℚ)^2) := integer_phase_projects he (norm j) O
    rw [←Q]
    rcases abs_eq_abs.mp (fit j) with H|H
    · rwa [H] at B
    · have C := projects_neg_coordinate B
      simpa only [H,Int.cast_neg,neg_div,neg_neg] using C
  obtain ⟨p,q⟩ := projected_signed_corner_progression P nd minus doubled sa sb sc
  let v : ℂˣ := ∏ j, z j ^ cornerProgressionExponents minus doubled sa sb sc j
  have E : (v:ℂ)=∏ j, gaussPhase (w j)^cornerProgressionExponents minus doubled sa sb sc j := by
    simp [v,z,Units.coe_prod]
  rw [←E]
  change v≠1 at p
  change v≠ -1 at q
  exact ⟨fun h => p (Units.ext h),fun h => q (Units.ext h)⟩

#print axioms projected_signed_corner_progression
#print axioms grid_word_corner_progression
end GlobalQuartet

namespace MagicSquareCenter.PhaseRelations
open ThreePrimeResidual GlobalQuartet
open MagicSquareCenter.GaussianWords (weight)

/-- The normalized valuation matrix for the physical words has no kernel
vector of this signed 1, 1, 2 shape for either edge. -/
theorem corner_progression_not_in_kernel {e : ℕ} {a b : ℤ} (he : 0<e)
    (distinct : (grid ((e:ℤ)^2) a b).Injective2)
    (π : e.primeFactors → G) (idx : e.primeFactors → Fin 4 → ℕ)
    (N : ∀ i, normZ (π i)=(i:ℕ)) (bound : ∀ i j, idx i j≤2*e.factorization i)
    (fit : ∀ j, |offset (columnWords π (fun i => e.factorization i) idx j)|=|directions a b j|)
    (minus : Bool) (doubled : Fin 3) (sa sb sc : Bool) :
    (fun j => (cornerProgressionExponents minus doubled sa sb sc j:ℚ)) ∉ LinearMap.ker
      (Matrix.of (fun (i : e.primeFactors) j => weight (e.factorization i) (idx i j))).mulVecLin := by
  intro K
  have hp (i : e.primeFactors) := Nat.mem_primeFactors.mp i.property
  have pos (i : e.primeFactors) : 0<e.factorization i :=
    (hp i).1.factorization_pos_of_dvd he.ne' (hp i).2.1
  have nz (i : e.primeFactors) : π i≠0 := (gaussian_prime_of_norm (hp i).1 (N i)).ne_zero
  exact (grid_word_corner_progression he distinct _ (columnWords_norm he π idx N bound)
    fit minus doubled sa sb sc).1 (character_one_of_mem_ker π nz _ pos idx bound _ K)

#print axioms corner_progression_not_in_kernel
end MagicSquareCenter.PhaseRelations
