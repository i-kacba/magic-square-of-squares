import MagicSquareResearch.MixedCantorLogArithmetic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.Tactic.ComputeDegree

/-! The affine coordinate ring and the squarefreeness certificate for the mixed curve. -/
namespace MagicSquareCenter.MixedCantorGeometry

open Polynomial MixedCantorLog
noncomputable section

/-- The basis is 1, Y, with multiplication determined by Y² = g(X). -/
abbrev Affine := QuadraticAlgebra ℚ[X] curve 0

def base : ℚ[X] →+* Affine := algebraMap ℚ[X] Affine
def Y : Affine := QuadraticAlgebra.omega

@[simp] theorem Y_mul_Y : Y*Y = base curve := by
  exact QuadraticAlgebra.omega_mul_omega_eq_mk

theorem Y_sub_ne_zero (w : ℚ[X]) : Y-base w≠0 := by
  intro h
  have E := congrArg QuadraticAlgebra.im h
  change (1-0 : ℚ[X])=0 at E
  simp at E

theorem Y_sub_mul_add (w : ℚ[X]) :
    (Y-base w)*(Y+base w) = base (curve-w^2) := by
  calc
    _ = Y*Y-(base w)^2 := by ring
    _ = _ := by rw [Y_mul_Y, map_sub, map_pow]

private theorem expanded_curve :
    curve = (X:ℚ[X])^5-C 16*X^4+C 126*X^3+C 80*X^2+X := by
  polynomial_identity

theorem curve_degree : curve.natDegree=5 := by
  rw [expanded_curve]
  compute_degree!

private theorem expanded_derivative :
    curve.derivative = C 5*(X:ℚ[X])^4-C 64*X^3+C 378*X^2+C 160*X+1 := by
  rw [expanded_curve]
  apply Polynomial.funext
  intro x
  simp only [derivative_add, derivative_sub, derivative_mul, derivative_pow, derivative_X,
    derivative_C, zero_mul, zero_add, mul_one, eval_add, eval_sub, eval_mul,
    eval_pow, eval_C, eval_X, eval_one]
  norm_num
  ring

theorem curve_coprime_derivative : IsCoprime curve curve.derivative := by
  refine ⟨poly [-292542269/909312, -234324165/303104, 39649875/303104, -9288125/909312],
    poly [1, 147052349/909312, 234258239/909312, -29734325/909312, 1857625/909312], ?_⟩
  rw [expanded_derivative]
  polynomial_identity

private theorem norm_eq_zero {z : Affine} (hz : z.norm=0) : z=0 := by
  have E : z.re^2 = curve*z.im^2 := by
    simp only [QuadraticAlgebra.norm_def, zero_mul, add_zero] at hz
    linear_combination hz
  have imZero : z.im=0 := by
    by_contra hm
    have hg : curve≠0 := by
      intro h
      have H := curve_degree
      rw [h, natDegree_zero] at H
      contradiction
    have H := congrArg natDegree E
    rw [natDegree_pow, natDegree_mul hg (pow_ne_zero _ hm), curve_degree, natDegree_pow] at H
    omega
  have reZero : z.re=0 := by simpa [imZero] using E
  ext <;> simp [imZero,reZero]

private instance : NoZeroDivisors Affine where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have H := congrArg (QuadraticAlgebra.norm (a := curve) (b := 0)) h
    rw [map_mul, QuadraticAlgebra.norm_zero] at H
    exact (mul_eq_zero.mp H).imp norm_eq_zero norm_eq_zero

instance affineDomain : IsDomain Affine := NoZeroDivisors.to_isDomain _

theorem base_ne_zero {f : ℚ[X]} (h : f≠0) : base f≠0 := by
  intro hz
  exact h (QuadraticAlgebra.algebraMap_injective (hz.trans (map_zero base).symm))

theorem base_const_unit {c : ℚ} (h : c≠0) : IsUnit (base (C c)) :=
  (isUnit_iff_ne_zero.mpr h).map (base.comp C)

theorem coprime_mem_top (I : Ideal Affine) (h : base curve∈I) (hd : base curve.derivative∈I) : I=⊤ := by
  obtain ⟨a,b,e⟩ := curve_coprime_derivative
  have E := congrArg base e
  rw [map_add, map_mul, map_mul, map_one] at E
  exact (Ideal.eq_top_iff_one I).mpr (E ▸ I.add_mem (I.mul_mem_left _ h) (I.mul_mem_left _ hd))

#print axioms curve_coprime_derivative
#print axioms affineDomain

end
end MagicSquareCenter.MixedCantorGeometry

