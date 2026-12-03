import MagicSquareResearch.MixedDyadicMumfordSpanPoints

/-! Every rational Mumford chart of degree at most two excludes the fourth global mask bit. -/
namespace MagicSquareCenter.MixedDyadicMumfordSpan
open MixedDyadicDivisors MixedDyadicSquareclass MixedKummerReal MixedKummerNorm Polynomial
noncomputable section

private def translated (u : ℚ[X]) : Fin 3 → Q :=
  let a : Q := u.coeff 0
  let b : Q := u.coeff 1
  let c : Q := u.coeff 2
  ![a+b+c,2*b+4*c,4*c]

private theorem expansion {u : ℚ[X]} (deg : u.natDegree≤2) {E : Type*}
    [Field E] [CharZero E] [Algebra Q E] (t : E) :
    aeval (1+2*t) u=form (algebraMap Q _ (translated u 0)) (algebraMap Q _ (translated u 1))
      (algebraMap Q _ (translated u 2)) t := by
  rw [aeval_eq_sum_range' (n:=3) (by omega)]
  simp [Finset.sum_range_succ,translated,form,map_ratCast,map_ofNat,Rat.smul_def]
  ring

private theorem translated_nz {u : ℚ[X]} (M : u.Monic) (deg : u.natDegree≤2) :
    ∃ i, translated u i≠0 := by
  by_contra! h
  have H0 := h 0
  have H1 := h 1
  have H2 := h 2
  change (u.coeff 0:Q)+(u.coeff 1:Q)+(u.coeff 2:Q)=0 at H0
  change 2*(u.coeff 1:Q)+4*(u.coeff 2:Q)=0 at H1
  change 4*(u.coeff 2:Q)=0 at H2
  have hc : u.coeff 2=0 := by exact_mod_cast (show (u.coeff 2:Q)=0 by linear_combination H2/4)
  have hb : u.coeff 1=0 := by rw [hc] at H1; exact_mod_cast (show (u.coeff 1:Q)=0 by linear_combination H1/2)
  have ha : u.coeff 0=0 := by rw [hc,hb] at H0; simpa using H0
  have LC := M.coeff_natDegree
  have d : u.natDegree=0 ∨ u.natDegree=1 ∨ u.natDegree=2 := by omega
  rcases d with d|d|d <;> rw [d] at LC <;> simp_all

private theorem actual_eval (f : Factors) (o : Bool) (u : ℚ[X]) :
    globalEval f o (mumfordValue u)=(-1:Local f o)^u.natDegree*aeval (root f o) u := by
  rw [mumfordValue,map_mul,map_pow,map_neg,map_one]
  change _ * AdjoinRoot.lift _ _ _ (AdjoinRoot.mk _ u)=_
  rw [AdjoinRoot.lift_mk]
  rfl

theorem chart_even (f : Factors) {u v : ℚ[X]} (M : u.Monic) (deg : u.natDegree≤2)
    (divides : u∣MixedKummerReal.curve ℚ-v^2) :
    ∃ o, Even (norm (frame f o) (globalEval f o (mumfordValue u))).valuation := by
  obtain ⟨k,w,nk,W,i,one⟩ := primitive (translated u) (translated_nz M deg)
  have prim : red (w 0)=1 ∨ red (w 1)=1 ∨ red (w 2)=1 := by fin_cases i <;> tauto
  have formEq {E : Type} [Field E] [CharZero E] [Algebra Q E] (t : E) :
      aeval (1+2*t) u=algebraMap Q _ k * form (algebraMap Q _ (inc (w 0)))
        (algebraMap Q _ (inc (w 1))) (algebraMap Q _ (inc (w 2))) t := by
    rw [expansion deg,W 0,W 1,W 2]
    simp [form]; ring
  have points (r : O) (R : form (w 0) (w 1) (w 2) r=0) :
      ∃ y : Q, y^2=abscissa r*quartic (abscissa r) := by
    have H := formEq (inc r)
    have root : aeval (abscissa r) u=0 := by
      simpa only [abscissa,map_add,map_one,map_mul,map_ofNat,Algebra.algebraMap_self_apply,
        ←map_form, R,map_zero,mul_zero] using H
    obtain ⟨q,D⟩ := divides
    have E := congrArg (aeval (abscissa r) : ℚ[X] →ₐ[ℚ] Q) D
    refine ⟨aeval (abscissa r) v,?_⟩
    have curveEq : abscissa r*quartic (abscissa r)-(aeval (abscissa r) v)^2=0 := by
      simpa [MixedKummerReal.curve,MixedQuarticOrder.poly,quartic,map_ofNat,root] using E
    exact (sub_eq_zero.mp curveEq).symm
  obtain ⟨o,H⟩ := primitive_even f _ _ _ prim points
  let C := frame f o
  have z : root f o=1+2*C.intMap (node f o) := by rw [←node_at f o,map_add,map_one,map_mul,map_ofNat]
  have at_eq : aeval (root f o) u=algebraMap Q _ k*atNode f o (w 0) (w 1) (w 2) := by
    rw [z,formEq]
    simp [atNode,intValue,map_form,C.intMap_const,coeffIn,C]
  have evalEq : globalEval f o (mumfordValue u)=
      algebraMap Q _ ((-1:Q)^u.natDegree*k)*atNode f o (w 0) (w 1) (w 2) := by
    rw [actual_eval,at_eq,map_mul,map_pow,map_neg,map_one,mul_assoc]
  refine ⟨o,?_⟩
  rw [evalEq,map_mul,norm_scalar]
  by_cases zero : norm C (atNode f o (w 0) (w 1) (w 2))=0
  · change Even ((_ * norm C _ : Q).valuation)
    rw [zero,mul_zero,Padic.valuation_zero]; exact ⟨0,by simp⟩
  · rw [Padic.valuation_mul (pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ (by norm_num)) nk)) zero,Padic.valuation_pow]
    exact (even_two.mul_right _).add H

theorem mumford_last_bit {u v : ℚ[X]} (M : u.Monic) (deg : u.natDegree≤2)
    (divides : u∣MixedKummerReal.curve ℚ-v^2) (m : BitVec 4) {q : MixedQuarticOrder.K} (nq : q≠0)
    (repr : maskRepresentative dyadicGenerator m=mumfordValue u*q^2) : m.getLsbD 3=false := by
  by_contra! hi
  obtain ⟨f⟩ := exact_factors
  obtain ⟨o,H⟩ := chart_even f M deg divides
  have V := named_odd f o (frame f o) m (by simpa using hi)
  rw [repr,map_mul,map_pow,map_mul,map_pow] at V
  have NZ : mumfordValue u≠0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
    (AdjoinRoot.mk_ne_zero_of_natDegree_lt (MixedQuarticOrder.poly_monic ℚ) M.ne_zero
      (by rw [MixedQuarticOrder.poly_natDegree]; omega))
  rw [Padic.valuation_mul (norm_nz _ ((_root_.map_ne_zero _).mpr NZ))
    (pow_ne_zero 2 (norm_nz _ ((_root_.map_ne_zero _).mpr nq))),Padic.valuation_pow] at V
  obtain ⟨j,J⟩ := H
  omega

#print axioms chart_even
#print axioms mumford_last_bit
end
end MagicSquareCenter.MixedDyadicMumfordSpan
