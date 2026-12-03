import MagicSquareResearch.Edge01MordellWeilComposition

/-! The sum of two reduced Edge01 charts needs at most one complementary abscissa. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01MordellWeil

open Polynomial Edge01Abel Edge01Abel.Cantor Edge01SelmerRank
open scoped nonZeroDivisors
noncomputable section

open MagicSquareCenter.MixedKummerAddition (commonFactor composed composition_factorization composed_monic)

private theorem complement (A : Chart) :
    let q := (curve-A.v^2)/A.u
    q≠0 ∧ curve-A.v^2=A.u*q := by
  let q := (curve-A.v^2)/A.u
  have E : curve-A.v^2=A.u*q := (EuclideanDomain.mul_div_cancel' A.monic.ne_zero A.valid).symm
  refine ⟨?_,E⟩
  intro z
  change q=0 at z
  rw [z,mul_zero] at E
  have H := congrArg natDegree (sub_eq_zero.mp E)
  rw [show curve.natDegree=5 from curve_degree,natDegree_pow] at H
  omega

private def complementChart (A : Chart) : Chart :=
  let q := (curve-A.v^2)/A.u
  let b := q*C q.leadingCoeff⁻¹
  have lc := leadingCoeff_ne_zero.mpr (complement A).1
  let B : Chart := ⟨b,-A.v,monic_mul_leadingCoeff_inv (complement A).1,by
    refine ⟨A.u*C q.leadingCoeff,?_⟩
    rw [neg_sq,(complement A).2,show b*(A.u*C q.leadingCoeff)=
      A.u*q*(C q.leadingCoeff⁻¹*C q.leadingCoeff) by dsimp [b]; ring,
      ←map_mul,inv_mul_cancel₀ lc,map_one,mul_one]⟩
  reduceOrdinate B

def reducedOnce (A : Chart) : Chart := if A.u.natDegree≤2 then A else complementChart A

private theorem complement_class (A : Chart) : chartClass (complementChart A)=chartClass A := by
  let q := (curve-A.v^2)/A.u
  let b := q*C q.leadingCoeff⁻¹
  have lc : q.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr (complement A).1
  let O : Chart := ⟨1,0,monic_one,one_dvd _⟩
  have f : curve-A.v^2=C q.leadingCoeff*(A.u*O.u)*b := by
    change curve-A.v^2=C q.leadingCoeff*(A.u*1)*b
    rw [(complement A).2,show C q.leadingCoeff*(A.u*1)*b=
      A.u*q*(C q.leadingCoeff⁻¹*C q.leadingCoeff) by dsimp [b]; ring,
      ←map_mul,inv_mul_cancel₀ lc,map_one,mul_one]
  have e := reduced_class A O (complementChart A) lc f (by simp) (one_dvd _) (by
    change b∣A.v+(-A.v)%ₘ b
    simpa only [sub_neg_eq_add,add_comm] using dvd_modByMonic_sub (-A.v) b)
  rw [chart_degree_zero (A:=O) (by simp [O]),add_zero] at e
  exact e

theorem reduced_sum_formula (x y : DivisorClass) :
    reducedChart (x+y)=reducedOnce (composedChart (reducedChart x) (reducedChart y)) := by
  let A := reducedChart x
  let B := reducedChart y
  let S := composedChart A B
  have cls : chartClass S=x+y := by rw [show chartClass S=chartClass A+chartClass B from composed_class A B,(reduced_spec x).2,(reduced_spec y).2]
  have deg : S.u.natDegree≤4 := by
    let d := commonFactor A.u A.v B.u B.v
    have e := composition_factorization (v₁:=A.v) (u₂:=B.u) (v₂:=B.v) A.monic.ne_zero
    change A.u*B.u=d^2*S.u at e
    have dn : d≠0 := by
      intro z
      exact (mul_ne_zero A.monic.ne_zero B.monic.ne_zero) (by simpa [z] using e)
    have H := congrArg natDegree e
    rw [A.monic.natDegree_mul B.monic,natDegree_mul (pow_ne_zero _ dn) S.monic.ne_zero] at H
    have a : A.u.natDegree≤2 := (reduced_spec x).1.1
    have b : B.u.natDegree≤2 := (reduced_spec y).1.1
    omega
  have ordinateSmall : S.v.degree<S.u.degree := degree_modByMonic_lt _ S.monic
  change reducedChart (x+y)=reducedOnce S
  by_cases small : S.u.natDegree≤2
  · rw [reducedOnce,if_pos small,←cls]
    exact reduced_of_chart ⟨small,ordinateSmall⟩
  rw [reducedOnce,if_neg small]
  have castClass := (complement_class S).trans cls
  rw [←castClass]
  apply reduced_of_chart
  let q := (curve-S.v^2)/S.u
  have qn : q≠0 := (complement S).1
  have degree := natDegree_sub_le curve (S.v^2)
  rw [(complement S).2,natDegree_mul S.monic.ne_zero qn,show curve.natDegree=5 from curve_degree,natDegree_pow] at degree
  have vd : S.v.natDegree<S.u.natDegree := by
    by_cases zero : S.v=0
    · rw [zero,natDegree_zero]; omega
    · apply (natDegree_lt_iff_degree_lt zero).mpr
      simpa only [degree_eq_natDegree S.monic.ne_zero] using ordinateSmall
  constructor
  · change (q*C q.leadingCoeff⁻¹).natDegree≤2
    rw [natDegree_mul_C (inv_ne_zero (leadingCoeff_ne_zero.mpr qn))]
    omega
  · exact degree_modByMonic_lt _ (complementChart S).monic

theorem complement_u (A : Chart) :
    (complementChart A).u =
      let q := (curve-A.v^2)/A.u
      q*C q.leadingCoeff⁻¹ := rfl

theorem complement_v (A : Chart) :
    (complementChart A).v = (-A.v)%ₘ (complementChart A).u := rfl

#print axioms reduced_sum_formula
end
end MagicSquares.Witness.EdgeSieve.Edge01MordellWeil
