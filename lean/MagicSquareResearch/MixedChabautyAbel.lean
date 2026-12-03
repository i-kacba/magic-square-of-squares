import MagicSquareResearch.MixedChabautyAbelInterpolation
import Mathlib.RingTheory.Derivation.MapCoeffs

/-! Differentiating a family of functions `y-W(x)` on the same curve. -/

namespace MagicSquareCenter.MixedChabautyAbel

open Polynomial Finset
open scoped Polynomial

section Derivation

variable {R : Type*} [CommRing R] [Differential R]

/-- Differentiate both the coefficients and the evaluation point. -/
theorem deriv_eval (W : R[X]) (x : R) :
    Differential.deriv (W.eval x) =
      (Differential.mapCoeffs W).eval x+W.derivative.eval x*Differential.deriv x := by
  exact Differential.deriv_aeval_eq x W

theorem parameter_derivative_degree_le (W : R[X]) :
    (Differential.mapCoeffs W).natDegree≤W.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [Differential.coeff_mapCoeffs,coeff_eq_zero_of_natDegree_lt hi,map_zero]

/-- The parameter derivative of a root is obtained by differentiating
the graph and curve equations. No derivative of the splitting factor
or of the leading coefficient is needed. -/
theorem curve_tangent (g W : R[X]) (fixed : Differential.mapCoeffs g=0)
    {x y : R} (curve : y^2=g.eval x) (graph : y=W.eval x) :
    (g-W^2).derivative.eval x*Differential.deriv x =
      2*y*(Differential.mapCoeffs W).eval x := by
  have E := congrArg Differential.deriv curve
  rw [Derivation.leibniz_pow,deriv_eval,fixed,eval_zero,zero_add] at E
  have E' : 2*y*Differential.deriv y=g.derivative.eval x*Differential.deriv x := by
    simpa [nsmul_eq_mul,smul_eq_mul,mul_assoc] using E
  have H := congrArg Differential.deriv graph
  rw [deriv_eval] at H
  simp only [derivative_sub,derivative_pow,eval_sub,eval_mul,eval_C,
    show (2:ℕ)-1=1 by decide,pow_one,Nat.cast_ofNat,←graph]
  linear_combination -E'+2*y*H

end Derivation

section FieldTrace

variable {K ι : Type*} [Field K] [CharZero K] [DecidableEq ι]

theorem abel_velocity_trace [Differential K] (s : Finset ι) (x y : ι → K)
    (inj : Set.InjOn x s) (g W : K[X]) (fixed : Differential.mapCoeffs g=0)
    {c : K} (cne : c≠0) (split : g-W^2=C c*Lagrange.nodal s x) (j : ℕ)
    (small : (X^j*Differential.mapCoeffs W).degree<(s.card:WithBot ℕ))
    (yn : ∀ i ∈ s, y i≠0)
    (curve : ∀ i ∈ s, (y i)^2=g.eval (x i)) (graph : ∀ i ∈ s, y i=W.eval (x i)) :
    (∑ i ∈ s, (x i)^j*(Differential.deriv (x i)/(2*y i))) =
      (X^j*Differential.mapCoeffs W).coeff (s.card-1)/c := by
  exact sum_velocities_eq_coeff s x y (fun i => Differential.deriv (x i)) inj cne split _ j
    small yn (fun i hi => curve_tangent g W fixed (curve i hi) (graph i hi))

/-- The finite trace at a quintic fibre. A cubic derivative gives precisely its
leading velocity term for the second differential. -/
theorem quintic_trace (s : Finset ι) (x y dx : ι → K) (inj : Set.InjOn x s)
    (size : s.card=5) {F : K[X]} (split : F=C 1*Lagrange.nodal s x)
    (A : K[X]) (deg : A.natDegree≤3) (yn : ∀ i ∈ s, y i≠0)
    (tangent : ∀ i ∈ s, F.derivative.eval (x i)*dx i=2*y i*A.eval (x i)) :
    (∑ i ∈ s, dx i/(2*y i))=0 ∧
      (∑ i ∈ s, x i*(dx i/(2*y i)))=A.coeff 3 := by
  have dim (j : ℕ) (hj : j≤1) : (X^j*A).natDegree≤4 := by
    have H := natDegree_mul_le (p:= (X:K[X])^j) (q:=A)
    rw [natDegree_X_pow] at H
    exact H.trans (by omega)
  have trace (j : ℕ) (hj : j≤1) := sum_velocities_eq_coeff s x y dx inj one_ne_zero split A j
    (by rw [size]; exact degree_le_natDegree.trans_lt (by exact_mod_cast (show (X^j*A).natDegree<5 from by have := dim j hj; omega))) yn tangent
  have Z := trace 0 (by decide)
  have O := trace 1 (by decide)
  rw [size] at Z O
  simp only [pow_zero,one_mul,Nat.reduceSub,div_one,pow_one] at Z O
  rw [coeff_eq_zero_of_natDegree_lt (show A.natDegree<4 by omega)] at Z
  rw [mul_comm X A] at O
  rw [show (4:ℕ)=3+1 by decide,coeff_mul_X] at O
  exact ⟨Z,O⟩

/-- On the sextic chart both finite traces vanish, even when the nonzero
leading coefficient varies in the parameter. -/
theorem sextic_trace (s : Finset ι) (x y dx : ι → K) (inj : Set.InjOn x s)
    (size : s.card=6) {F : K[X]} {c : K} (cne : c≠0) (split : F=C c*Lagrange.nodal s x)
    (A : K[X]) (deg : A.natDegree≤3) {j : ℕ} (hj : j≤1)
    (yn : ∀ i ∈ s, y i≠0)
    (tangent : ∀ i ∈ s, F.derivative.eval (x i)*dx i=2*y i*A.eval (x i)) :
    (∑ i ∈ s, (x i)^j*(dx i/(2*y i)))=0 := by
  have H := natDegree_mul_le (p:= (X:K[X])^j) (q:=A)
  rw [natDegree_X_pow] at H
  have small : (X^j*A).natDegree<5 := by omega
  have num : (X^j*A).coeff (s.card-1)=0 := by
    rw [size]
    exact coeff_eq_zero_of_natDegree_lt small
  rw [sum_velocities_eq_coeff s x y dx inj cne split A j
    (by rw [size]; exact degree_le_natDegree.trans_lt (by exact_mod_cast (show (X^j*A).natDegree<6 by omega))) yn tangent,num,zero_div]

end FieldTrace

#print axioms curve_tangent
#print axioms abel_velocity_trace
#print axioms quintic_trace
#print axioms sextic_trace

end MagicSquareCenter.MixedChabautyAbel
