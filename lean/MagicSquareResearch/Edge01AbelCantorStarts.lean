import MagicSquareResearch.Edge01AbelCantorGeometry
import MagicSquareResearch.Edge01AbelEndpoint

/-! The exact rational seed, branch and first two Cantor outputs on 01. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor

open Edge01Abel Edge01SquareDisk Polynomial
open scoped nonZeroDivisors
noncomputable section

private theorem seed_on_curve : (X-C (1:ℚ))∣curve-(C 3)^2 := by
  apply dvd_iff_isRoot.mpr
  simpa only [IsRoot,eval_sub,eval_pow,eval_C,sub_eq_zero] using center_curve.symm

def seed : Chart := ⟨X-C 1,C 3,monic_X_sub_C 1,seed_on_curve⟩

private theorem branch_on_curve : (X:ℚ[X])∣curve-0^2 := by
  refine ⟨3*(21-20*(X:ℚ[X])^2)*(80-77*(X:ℚ[X])^2),?_⟩
  unfold curve curvePolynomial
  ring

def branch : Chart := ⟨X,0,monic_X,branch_on_curve⟩

theorem seed_ideal : chartIdeal seed=centerIdeal := by
  apply Units.ext
  rw [chart_value,centerIdeal,ordinaryIdeal_value]
  rfl

theorem twice_branch : chartClass branch+chartClass branch=0 := by
  have E : conjugate branch=branch := by
    simp [branch,conjugate]
  simpa only [E] using class_conjugate branch

private theorem translated_seed_on_curve : X*(X-C (1:ℚ))∣curve-(C 3*X)^2 := by
  refine ⟨C (4620:ℚ)*X^3+C 4620*X^2-C 5031*X-C 5040,?_⟩
  apply Polynomial.funext
  intro t
  rw [eval_sub,eval_curvePolynomial]
  simp only [eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

/-- The actual denominator ideal used to translate 483P+W into the kernel. -/
def translatedSeed : Chart :=
  ⟨X*(X-C 1),C 3*X,monic_X.mul (monic_X_sub_C 1),translated_seed_on_curve⟩

theorem translated_seed_class : chartClass translatedSeed=chartClass branch+chartClass seed := by
  apply unreduced_class branch seed translatedSeed rfl
  · show (X:ℚ[X])∣C 3*X-0
    rw [sub_zero,mul_comm]
    exact dvd_mul_right _ _
  · show X-C (1:ℚ)∣C 3*X-C 3
    refine ⟨C 3,?_⟩
    simp [mul_sub,sub_mul, mul_comm X]

private def tangentV : ℚ[X] := C (277/2)-C (271/2)*X

private theorem double_seed_on_curve : (X-C (1:ℚ))^2∣curve-tangentV^2 := by
  refine ⟨C (4620:ℚ)*X^3+C 9240*X^2+C 4209*X-C (76729/4),?_⟩
  apply Polynomial.funext
  intro t
  rw [eval_sub,eval_curvePolynomial]
  simp only [tangentV,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

def doubleSeed : Chart := ⟨(X-C 1)^2,tangentV,(monic_X_sub_C 1).pow 2,double_seed_on_curve⟩

theorem double_seed_class : chartClass doubleSeed=chartClass seed+chartClass seed := by
  have hp : doubleSeed.u=seed.u*seed.u := by simp [doubleSeed,seed,pow_two]
  have hv : seed.u∣doubleSeed.v-seed.v := by
    change X-C (1:ℚ)∣C (277/2)-C (271/2)*X-C 3
    refine ⟨C (-271/2),?_⟩
    apply Polynomial.funext
    intro t
    simp only [eval_sub,eval_mul,eval_C,eval_X]
    ring
  exact unreduced_class seed seed doubleSeed hp hv hv

#print axioms translated_seed_class
#print axioms double_seed_class
#print axioms twice_branch

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor

