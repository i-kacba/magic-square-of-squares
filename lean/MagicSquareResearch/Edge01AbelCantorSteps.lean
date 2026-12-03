import MagicSquareResearch.Edge01AbelCantorGeometry
import MagicSquareResearch.Edge01AbelCantorInverse

/-! Exact interpolation over the rational local coefficient ring. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor

open Edge01Abel Edge01SquareDisk Polynomial
noncomputable section

abbrev model : R[X] := curvePolynomial R

structure IntegralChart where
  u : R[X]
  v : R[X]
  monic : u.Monic
  v_small : v.natDegree < u.natDegree
  valid : u ∣ model-v^2

theorem map_curve {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) :
    (curvePolynomial S).map f=curvePolynomial T := by
  simp only [curvePolynomial,Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_sub,
    Polynomial.map_ofNat,map_X]

def IntegralChart.exact (A : IntegralChart) : Chart :=
  ⟨A.u.map rational,A.v.map rational,A.monic.map rational,by
    simpa only [map_curve,Polynomial.map_sub,Polynomial.map_pow] using Polynomial.map_dvd rational A.valid⟩

private theorem remainder_mul_sub_dvd {a b d i : R[X]} (h : b ∣ a*i-1) :
    b ∣ a*((d*i)%ₘ b)-d := by
  have E : a*((d*i)%ₘ b)-d =
      a*((d*i)%ₘ b-d*i)+(a*i-1)*d := by ring
  rw [E]
  exact dvd_add ((dvd_modByMonic_sub _ _).mul_left _) (h.mul_right _)

def secantOrd (A B : IntegralChart) (i : R[X]) : R[X] :=
  A.v+A.u*(((B.v-A.v)*i)%ₘ B.u)

theorem secant_congruences (A B : IntegralChart) {i : R[X]} (hi : B.u ∣ A.u*i-1) :
    A.u ∣ secantOrd A B i-A.v ∧ B.u ∣ secantOrd A B i-B.v ∧
      A.u*B.u ∣ model-(secantOrd A B i)^2 := by
  have ha : A.u ∣ secantOrd A B i-A.v := by
    unfold secantOrd
    rw [add_sub_cancel_left]
    exact dvd_mul_right _ _
  have hb : B.u ∣ secantOrd A B i-B.v := by
    have h := remainder_mul_sub_dvd (d := B.v-A.v) hi
    rwa [show A.u*(((B.v-A.v)*i)%ₘ B.u)-(B.v-A.v)=secantOrd A B i-B.v by
      unfold secantOrd; ring] at h
  have cop : IsCoprime A.u B.u := by
    obtain ⟨q,hq⟩ := hi
    refine ⟨i,-q,?_⟩
    linear_combination hq
  have moved {C : IntegralChart} {y : R[X]} (hc : C.u∣y-C.v) :
      C.u ∣ model-y^2 := by
    rw [show model-y^2=(model-C.v^2)-(y-C.v)*(y+C.v) by ring]
    exact dvd_sub C.valid (hc.mul_right _)
  exact ⟨ha,hb,cop.mul_dvd (moved ha) (moved hb)⟩

def tangentOrd (A : IntegralChart) (i : R[X]) : R[X] :=
  A.v+A.u*((((model-A.v^2)/ₘ A.u)*i)%ₘ A.u)

theorem tangent_congruences (A : IntegralChart) {i : R[X]} (hi : A.u∣(2*A.v)*i-1) :
    A.u ∣ tangentOrd A i-A.v ∧ A.u*A.u ∣ model-(tangentOrd A i)^2 := by
  let q := (model-A.v^2)/ₘ A.u
  let t := (q*i)%ₘ A.u
  have hdiv : A.u*q=model-A.v^2 := by
    have H := modByMonic_add_div (model-A.v^2) A.u
    rwa [(modByMonic_eq_zero_iff_dvd A.monic).mpr A.valid,zero_add] at H
  have mod : A.u∣(2*A.v)*t-q := remainder_mul_sub_dvd hi
  constructor
  · have eq : tangentOrd A i-A.v=A.u*t := by unfold tangentOrd; dsimp only [t,q]; ring
    rw [eq]
    exact dvd_mul_right _ _
  · obtain ⟨z,hz⟩ := mod
    refine ⟨-z-t^2,?_⟩
    change model-(A.v+A.u*t)^2=(A.u*A.u)*(-z-t^2)
    linear_combination -hdiv-A.u*hz

/-- All input divisibility conditions and the scalar normalization hold in
the rational local ring. The ideal identity is therefore exact over Q. -/
theorem reduced_integral_class (A B C : IntegralChart) {w : R[X]} {c : R} (cn : c≠0)
    (factored : model-w^2=Polynomial.C c*(A.u*B.u)*C.u)
    (ha : A.u∣w-A.v) (hb : B.u∣w-B.v) (ho : C.u∣w+C.v) :
    chartClass C.exact=chartClass A.exact+chartClass B.exact := by
  apply reduced_class A.exact B.exact C.exact (w:=w.map rational) (c:=rational c)
  · exact (fun h => cn (Subtype.ext h))
  · have H := congrArg (Polynomial.map rational) factored
    simpa only [map_curve,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_mul,
      map_C,IntegralChart.exact] using H
  · simpa only [IntegralChart.exact,Polynomial.map_sub] using Polynomial.map_dvd rational ha
  · simpa only [IntegralChart.exact,Polynomial.map_sub] using Polynomial.map_dvd rational hb
  · simpa only [IntegralChart.exact,Polynomial.map_add] using Polynomial.map_dvd rational ho


theorem model_degree : model.natDegree=5 := by
  unfold model curvePolynomial
  compute_degree! <;> norm_num

def reducedQuotient (A B : IntegralChart) (w : R[X]) : R[X] :=
  (model-w^2)/ₘ (A.u*B.u)

theorem secant_bound (A B : IntegralChart) (i : R[X]) :
    (secantOrd A B i).natDegree < A.u.natDegree+B.u.natDegree := by
  have hB : B.u≠1 := by intro z; have h := B.v_small; rw [z,natDegree_one] at h; omega
  have low := natDegree_modByMonic_lt ((B.v-A.v)*i) B.monic hB
  have t := natDegree_mul_le (p:=A.u) (q:=((B.v-A.v)*i)%ₘ B.u)
  exact (natDegree_add_le _ _).trans_lt (max_lt (by have h:=A.v_small; omega) (by omega))

theorem tangent_bound (A : IntegralChart) (i : R[X]) :
    (tangentOrd A i).natDegree < A.u.natDegree+A.u.natDegree := by
  have hA : A.u≠1 := by intro z; have h := A.v_small; rw [z,natDegree_one] at h; omega
  have low := natDegree_modByMonic_lt (((model-A.v^2)/ₘ A.u)*i) A.monic hA
  have t := natDegree_mul_le (p:=A.u) (q:=(((model-A.v^2)/ₘ A.u)*i)%ₘ A.u)
  exact (natDegree_add_le _ _).trans_lt (max_lt (by have h:=A.v_small; omega) (by omega))

/-- The nonzero coefficient at degree two is obtained by lifting its
recorded modular inverse. The degree bound comes from the exact formulas,
so no vanishing of a higher coefficient is inferred from reduction. -/
theorem finish_reduction (A B : IntegralChart) {w : R[X]}
    (d₀ : 3≤A.u.natDegree+B.u.natDegree) (d₁ : A.u.natDegree+B.u.natDegree≤4)
    (wsmall : w.natDegree < A.u.natDegree+B.u.natDegree)
    (div : A.u*B.u∣model-w^2) (ha : A.u∣w-A.v) (hb : B.u∣w-B.v)
    {k : M} (hunit : reduction ((reducedQuotient A B w).coeff 2)*k=1) :
    ∃ C : IntegralChart, C.u.natDegree=2 ∧
      C.u.map reduction=Polynomial.C k*(reducedQuotient A B w).map reduction ∧
      C.v.map reduction=(-(w.map reduction))%ₘ (C.u.map reduction) ∧
      chartClass C.exact=chartClass A.exact+chartClass B.exact := by
  let q := reducedQuotient A B w
  have deg : (A.u*B.u).natDegree=A.u.natDegree+B.u.natDegree :=
    A.monic.natDegree_mul B.monic
  have degq : q.natDegree≤2 := by
    change ((model-w^2)/ₘ (A.u*B.u)).natDegree≤2
    rw [natDegree_divByMonic _ (A.monic.mul B.monic),deg]
    have hn := natDegree_sub_le model (w^2)
    rw [model_degree,natDegree_pow] at hn
    omega
  let c := q.coeff 2
  obtain ⟨j,hj,rj⟩ := lift_inverse (x:=c) hunit
  have cn : c≠0 := by intro E; rw [E,zero_mul] at hj; exact zero_ne_one hj
  have jn : j≠0 := by intro E; rw [E,mul_zero] at hj; exact zero_ne_one hj
  have qdeg : q.natDegree=2 := natDegree_eq_of_le_of_coeff_ne_zero degq cn
  let u := Polynomial.C j*q
  have udeg : u.natDegree=2 := by rw [show u=Polynomial.C j*q from rfl,natDegree_C_mul jn,qdeg]
  have um : u.Monic := by
    unfold Monic u
    rw [leadingCoeff_mul,leadingCoeff_C,leadingCoeff,qdeg,mul_comm]
    exact hj
  have ub : u≠1 := by intro E; rw [E,natDegree_one] at udeg; omega
  let v := (-w)%ₘ u
  have vs : v.natDegree < u.natDegree := natDegree_modByMonic_lt (-w) um ub
  have hv : u∣w+v := by
    simpa only [v,sub_neg_eq_add,add_comm] using dvd_modByMonic_sub (-w) u
  have divide : (A.u*B.u)*q=model-w^2 := by
    have H := modByMonic_add_div (model-w^2) (A.u*B.u)
    rwa [(modByMonic_eq_zero_iff_dvd (A.monic.mul B.monic)).mpr div,zero_add] at H
  have f : model-w^2=Polynomial.C c*(A.u*B.u)*u := by
    change model-w^2=Polynomial.C c*(A.u*B.u)*(Polynomial.C j*q)
    rw [show Polynomial.C c*(A.u*B.u)*(Polynomial.C j*q)=
      (Polynomial.C c*Polynomial.C j)*((A.u*B.u)*q) by ring,←map_mul,hj,map_one,one_mul,divide]
  have h : u∣model-v^2 := by
    rw [show model-v^2=(model-w^2)+(w+v)*(w-v) by ring,f]
    exact dvd_add (dvd_mul_left _ _) (hv.mul_right _)
  let C : IntegralChart := ⟨u,v,um,vs,h⟩
  refine ⟨C,udeg,?_,?_,reduced_integral_class A B C cn f ha hb hv⟩
  · simp only [C,u,Polynomial.map_mul,map_C,rj,q]
  · change ((-w)%ₘ u).map reduction=_
    rw [map_modByMonic reduction um,Polynomial.map_neg]

#print axioms finish_reduction
#print axioms secant_congruences
#print axioms tangent_congruences
#print axioms reduced_integral_class

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Cantor
