import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-! The finite-root trace of the two regular differentials on the open chart. -/

namespace MagicSquareCenter.MixedChabautyAbel

open Polynomial Finset
open scoped Polynomial

variable {K ι : Type*} [Field K] [DecidableEq ι]

theorem nodal_factorization (s : Finset ι) (x : ι → K) (inj : Set.InjOn x s)
    (F : K[X]) (Fne : F≠0) (deg : F.natDegree=s.card)
    (roots : ∀ i ∈ s, F.eval (x i)=0) :
    F=C F.leadingCoeff*Lagrange.nodal s x := by
  have cne : F.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr Fne
  have A : F.degree=(s.card:WithBot ℕ) := by rw [degree_eq_natDegree Fne,deg]
  have B : (C F.leadingCoeff*Lagrange.nodal s x).degree=(s.card:WithBot ℕ) := by
    rw [degree_C_mul cne,Lagrange.degree_nodal]
  apply Polynomial.eq_of_degree_le_of_eval_index_eq s inj A.le (A.trans B.symm)
  · have H : (Lagrange.nodal s x).Monic := Lagrange.nodal_monic
    rw [leadingCoeff_mul,leadingCoeff_C,H.leadingCoeff,mul_one]
  · intro i hi
    rw [roots i hi,eval_mul,Lagrange.eval_nodal_at_node hi,mul_zero]

theorem split_derivative_at_node (s : Finset ι) (x : ι → K)
    {F : K[X]} {c : K} (split : F=C c*Lagrange.nodal s x) {i : ι} (hi : i ∈ s) :
    F.derivative.eval (x i)=c*∏ j ∈ s.erase i, (x i-x j) := by
  rw [split,derivative_C_mul,eval_mul,eval_C,Lagrange.eval_nodal_derivative_eval_node_eq hi,
    Lagrange.eval_nodal]

theorem split_derivative_ne_zero (s : Finset ι) (x : ι → K)
    (inj : Set.InjOn x s) {F : K[X]} {c : K}
    (cne : c≠0) (split : F=C c*Lagrange.nodal s x) {i : ι} (hi : i ∈ s) :
    F.derivative.eval (x i)≠0 := by
  rw [split_derivative_at_node s x split hi]
  refine mul_ne_zero cne (Finset.prod_ne_zero_iff.mpr fun j hj => ?_)
  exact sub_ne_zero.mpr (fun e => (Finset.mem_erase.mp hj).1
    (inj (Finset.mem_erase.mp hj).2 hi e.symm))

/-- The factor on the right is the leading coefficient of the divisor
polynomial at the given parameter. It need not be constant in the family. -/
theorem sum_residues_eq_coeff (s : Finset ι) (x : ι → K) (inj : Set.InjOn x s)
    {F : K[X]} {c : K} (split : F=C c*Lagrange.nodal s x)
    (P : K[X]) (small : P.degree<(s.card:WithBot ℕ)) :
    (∑ i ∈ s, P.eval (x i)/F.derivative.eval (x i))=P.coeff (s.card-1)/c := by
  calc
    _ = ∑ i ∈ s, (P.eval (x i)/(∏ j ∈ s.erase i, (x i-x j)))/c := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [split_derivative_at_node s x split hi,div_div,mul_comm c]
    _ = _ := by rw [←Finset.sum_div,Lagrange.coeff_eq_sum inj small]

/-- At each finite root the differentiated equations give the displayed
velocity relation. Lagrange interpolation gives its exact trace. -/
theorem sum_velocities_eq_coeff [CharZero K] (s : Finset ι) (x y dx : ι → K)
    (inj : Set.InjOn x s) {F : K[X]} {c : K} (cne : c≠0)
    (split : F=C c*Lagrange.nodal s x) (A : K[X]) (j : ℕ)
    (small : (X^j*A).degree<(s.card:WithBot ℕ))
    (yn : ∀ i ∈ s, y i≠0)
    (tangent : ∀ i ∈ s, F.derivative.eval (x i)*dx i=2*y i*A.eval (x i)) :
    (∑ i ∈ s, (x i)^j*(dx i/(2*y i)))=(X^j*A).coeff (s.card-1)/c := by
  rw [←sum_residues_eq_coeff s x inj split (X^j*A) small]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hd := split_derivative_ne_zero s x inj cne split hi
  have hy : 2*y i≠0 := mul_ne_zero (by norm_num) (yn i hi)
  have e : dx i/(2*y i)=A.eval (x i)/F.derivative.eval (x i) := by
    apply (div_eq_div_iff hy hd).mpr
    simpa only [mul_comm] using tangent i hi
  rw [e,eval_mul,eval_pow,eval_X,mul_div_assoc]

#print axioms nodal_factorization
#print axioms sum_residues_eq_coeff
#print axioms sum_velocities_eq_coeff

end MagicSquareCenter.MixedChabautyAbel
