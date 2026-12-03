import MagicSquareResearch.MixedChabautyAbel
import MagicSquareResearch.MixedChabautyDiskCharts
import Mathlib.RingTheory.PowerSeries.Order

/-! The disappearing affine root and its contribution at the infinity chart. -/

namespace MagicSquareCenter.MixedChabautyAbel

open Polynomial Finset
open scoped Polynomial PowerSeries

/-- Multiply a polynomial of degree at most three by the cube of the
reciprocal parameter, then express it in that parameter. -/
noncomputable def reversedCubic {R : Type*} [CommRing R] (W : R[X]) : R[X] :=
  C (W.coeff 3)+C (W.coeff 2)*X+C (W.coeff 1)*X^2+C (W.coeff 0)*X^3

theorem reversedCubic_eval {K : Type*} [Field K] (W : K[X])
    (size : W.natDegree≤3) {x : K} (hx : x≠0) :
    (reversedCubic W).eval x⁻¹=W.eval x/x^3 := by
  have E : W.eval x = W.coeff 0+W.coeff 1*x+W.coeff 2*x^2+W.coeff 3*x^3 := by
    nth_rw 1 [W.as_sum_range_C_mul_X_pow' (show W.natDegree<4 by omega)]
    simp [Finset.sum_range_succ,add_assoc]
  simp [reversedCubic,E]
  field_simp [hx]
  ring

/-- At the special fibre with vanishing cubic coefficient, the polynomial in
the reciprocal coordinate has a simple root at zero. -/
theorem infinity_root_simple {R : Type*} [CommRing R] (G W : R[X])
    (G0 : G.coeff 0=0) (G1 : G.coeff 1=1) (W3 : W.coeff 3=0) :
    (G-(reversedCubic W)^2).eval 0=0 ∧
      (G-(reversedCubic W)^2).derivative.eval 0=1 := by
  have E : (reversedCubic W).eval 0=0 := by simp [reversedCubic,W3]
  have A : G.eval 0=0 := by rwa [←coeff_zero_eq_eval_zero]
  have B : G.derivative.eval 0=1 := by
    rw [←coeff_zero_eq_eval_zero,coeff_derivative]
    simpa using G1
  constructor
  · simp [eval_sub,eval_pow,A,E]
  · simp [derivative_sub,derivative_pow,eval_sub,eval_mul,E,B]

/-- At a monic quintic, the degree drops precisely when the cubic
coefficient of the graph polynomial vanishes. -/
theorem divisor_degree_and_leading {K : Type*} [Field K] (g W : K[X])
    (monic : g.Monic) (g5 : g.natDegree=5) (Wdeg : W.natDegree≤3) :
    (W.coeff 3=0 → (g-W^2).natDegree=5 ∧ (g-W^2).leadingCoeff=1) ∧
    (W.coeff 3≠0 → (g-W^2).natDegree=6 ∧ (g-W^2).leadingCoeff= -(W.coeff 3)^2) := by
  constructor
  · intro h
    have W2 : W.natDegree≤2 := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro n hn
      by_cases n3 : n=3
      · rwa [n3]
      · exact coeff_eq_zero_of_natDegree_lt (by omega)
    have lt : (W^2).natDegree<g.natDegree := by
      have L := natDegree_mul_le (p:=W) (q:=W)
      rw [g5,pow_two]
      omega
    exact ⟨(natDegree_sub_eq_left_of_natDegree_lt lt).trans g5,
      (leadingCoeff_sub_of_degree_lt (degree_lt_degree lt)).trans monic.leadingCoeff⟩
  · intro h
    have W3 : W.natDegree=3 := le_antisymm Wdeg (le_natDegree_of_ne_zero h)
    have S : (W^2).natDegree=6 := by rw [natDegree_pow,W3]
    have lt : g.natDegree<(W^2).natDegree := by omega
    refine ⟨(natDegree_sub_eq_right_of_natDegree_lt lt).trans S,?_⟩
    rw [leadingCoeff_sub_of_degree_lt' (degree_lt_degree lt),leadingCoeff_pow,leadingCoeff,W3]

open Classical in
/-- At infinity `v=1/x` has order two in the local parameter `w=y/x³`.
The numerator `w-v³W(1/v)` has order zero or one, according to the
nonvanishing or vanishing of the cubic coefficient. -/
theorem infinity_orders {K : Type*} [Field K] (W : K[X]) (v : K⟦X⟧)
    (v0 : v.constantCoeff=0)
    (equation : v*(1-16*v+126*v^2+80*v^3+v^4)=(PowerSeries.X:K⟦X⟧)^2) :
    (v^3).order=6 ∧
      (PowerSeries.X-Polynomial.aeval v (reversedCubic W)).order =
        if W.coeff 3=0 then 1 else 0 := by
  let H : K⟦X⟧ := 1-16*v+126*v^2+80*v^3+v^4
  have H0 : H.constantCoeff=1 := by simp [H,v0]
  have z : H.order=0 := by
    apply le_antisymm _ zero_le
    apply PowerSeries.order_le 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,H0]
    exact one_ne_zero
  have v2 : v.order=2 := by
    have h := congrArg PowerSeries.order equation
    change (v*H).order=(PowerSeries.X^2:K⟦X⟧).order at h
    simpa only [PowerSeries.order_mul,z,add_zero,PowerSeries.order_X_pow,Nat.cast_ofNat] using h
  have v1 : PowerSeries.coeff 1 v=0 :=
    PowerSeries.coeff_of_lt_order 1 (by rw [v2]; decide)
  let N := (PowerSeries.X:K⟦X⟧)-Polynomial.aeval v (reversedCubic W)
  have N0 : N.constantCoeff= -(W.coeff 3) := by
    simp [N,reversedCubic,v0]
  have N1 : PowerSeries.coeff 1 N=1 := by
    simp [N,reversedCubic,PowerSeries.coeff_one_pow,v0,v1]
  refine ⟨?_,?_⟩
  · rw [PowerSeries.order_pow,v2]
    decide
  · by_cases eq : W.coeff 3=0
    · rw [if_pos eq]
      apply (PowerSeries.order_eq_nat (n:=1)).mpr
      refine ⟨by rw [N1]; exact one_ne_zero,fun i hi => ?_⟩
      have ei : i=0 := by omega
      rw [ei,PowerSeries.coeff_zero_eq_constantCoeff_apply,N0,eq,neg_zero]
    · rw [if_neg eq]
      apply (PowerSeries.order_eq_nat (n:=0)).mpr
      refine ⟨?_,fun i hi => by omega⟩
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,N0]
      exact neg_ne_zero.mpr eq

section Moving

variable {R K : Type*} [CommRing R] [Differential R] [Field K]

/-- The extra root crosses infinity with vertical velocity equal to the
velocity of the cubic coefficient. The two regular differential
contributions there are zero and the negative of that velocity. -/
theorem moving_infinity_velocity (e : R →+* K) (G W : R[X])
    (fixed : Differential.mapCoeffs G=0) (linear : e (G.coeff 1)=1)
    {v w : R} (v0 : e v=0) (w0 : e w=0)
    (curve : w^2=G.eval v) (graph : w=(reversedCubic W).eval v) :
    e (Differential.deriv v)=0 ∧
      -(e v)*e (Differential.deriv w)/e (G.derivative.eval v)=0 ∧
      -e (Differential.deriv w)/e (G.derivative.eval v)= -e (Differential.deriv (W.coeff 3)) := by
  have atCenter (P : R[X]) : e (P.eval v)=e (P.coeff 0) := by
    rw [←Polynomial.eval_map_apply,v0,←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_map]
  have G1 : e (G.derivative.eval v)=1 := by
    rw [atCenter,Polynomial.coeff_derivative]
    simpa using linear
  have D := congrArg Differential.deriv curve
  rw [Derivation.leibniz_pow,deriv_eval,fixed,eval_zero,zero_add] at D
  have L : 2*w*Differential.deriv w=G.derivative.eval v*Differential.deriv v := by
    simpa [nsmul_eq_mul,smul_eq_mul,mul_assoc] using D
  have dv : e (Differential.deriv v)=0 := by
    have LL := congrArg e L
    simpa only [map_mul,map_ofNat,w0,mul_zero,zero_mul,G1,one_mul] using LL.symm
  have R3 : (reversedCubic W).coeff 0=W.coeff 3 := by simp [reversedCubic]
  have graphD := congrArg Differential.deriv graph
  rw [deriv_eval] at graphD
  have dw : e (Differential.deriv w)=e (Differential.deriv (W.coeff 3)) := by
    have J := congrArg e graphD
    simpa only [map_add,map_mul,dv,mul_zero,add_zero,atCenter (Differential.mapCoeffs _),
      Differential.coeff_mapCoeffs,R3] using J
  exact ⟨dv,by simp [v0],by simp [dw,G1]⟩

end Moving

section Compensation

variable {R K ι : Type*} [CommRing R] [Differential R] [Field K] [CharZero K] [DecidableEq ι]

/-- At the degree drop, the finite trace is canceled by the regular contribution
of the point moving through infinity. -/
theorem quintic_trace_with_infinity (e : R →+* K) (G W : R[X])
    (fixed : Differential.mapCoeffs G=0) (linear : e (G.coeff 1)=1)
    {v w : R} (v0 : e v=0) (w0 : e w=0)
    (curve : w^2=G.eval v) (graph : w=(reversedCubic W).eval v)
    (s : Finset ι) (x y dx : ι → K) (inj : Set.InjOn x s) (size : s.card=5)
    {F : K[X]} (split : F=C 1*Lagrange.nodal s x) (deg : W.natDegree≤3)
    (yn : ∀ i ∈ s, y i≠0)
    (tangent : ∀ i ∈ s, F.derivative.eval (x i)*dx i=
      2*y i*((Differential.mapCoeffs W).map e).eval (x i)) :
    (∑ i ∈ s, dx i/(2*y i))-(e v)*e (Differential.deriv w)/e (G.derivative.eval v)=0 ∧
    (∑ i ∈ s, x i*(dx i/(2*y i)))-e (Differential.deriv w)/e (G.derivative.eval v)=0 := by
  have A : ((Differential.mapCoeffs W).map e).natDegree≤3 :=
    Polynomial.natDegree_map_le.trans ((parameter_derivative_degree_le W).trans deg)
  obtain ⟨Z,O⟩ := quintic_trace s x y dx inj size split _ A yn tangent
  obtain ⟨_,u₀,u₁⟩ := moving_infinity_velocity e G W fixed linear v0 w0 curve graph
  rw [Polynomial.coeff_map,Differential.coeff_mapCoeffs] at O
  constructor
  · simp [Z,v0]
  · rw [O]
    linear_combination u₁

end Compensation

#print axioms reversedCubic_eval
#print axioms infinity_root_simple
#print axioms divisor_degree_and_leading
#print axioms infinity_orders
#print axioms quintic_trace_with_infinity

end MagicSquareCenter.MixedChabautyAbel
