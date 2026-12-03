import MagicSquareResearch.MixedChabautyAbel
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing

/-! Formal primitives cancel along a moving principal divisor on the split chart. -/

namespace MagicSquareCenter.MixedChabautyAbel

open Polynomial Finset
open scoped Polynomial PowerSeries

private theorem sum_pullbacks_zero {R ι : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [Differential R] [DecidableEq ι] (s : Finset ι) (x y b : ι → R)
    (inj : Set.InjOn x s) (g W : R[X]) (fixed : Differential.mapCoeffs g=0)
    {c : R} (cne : c≠0) (split : g-W^2=C c*Lagrange.nodal s x) (j : ℕ)
    (small : (X^j*Differential.mapCoeffs W).natDegree+1<s.card)
    (yn : ∀ i ∈ s, y i≠0)
    (curve : ∀ i ∈ s, (y i)^2=g.eval (x i)) (graph : ∀ i ∈ s, y i=W.eval (x i))
    (pullback : ∀ i ∈ s, 2*y i*b i=(x i)^j*Differential.deriv (x i)) :
    ∑ i ∈ s, b i=0 := by
  let L := FractionRing R
  let k : R →+* L := algebraMap R L
  have kinj : Function.Injective k := IsFractionRing.injective R L
  let F := g-W^2
  let A := Differential.mapCoeffs W
  let z (i : ι) := k (x i)
  let v (i : ι) := k (y i)
  let dz (i : ι) := k (Differential.deriv (x i))
  have zi : Set.InjOn z s := fun i hi k' hk h => inj hi hk (kinj h)
  have c0 : k c≠0 := fun h => cne (kinj (by simpa only [map_zero] using h))
  have H : F.map k=C (k c)*Lagrange.nodal s z := by
    have H := congrArg (Polynomial.map k) split
    simpa only [F,z,Polynomial.map_mul,Polynomial.map_C,Lagrange.nodal_eq,Polynomial.map_prod,
      Polynomial.map_sub,Polynomial.map_X] using H
  have deg : (X^j*A.map k).natDegree+1<s.card := by
    rw [←Polynomial.map_X k,←Polynomial.map_pow,←Polynomial.map_mul]
    exact (Nat.add_le_add_right Polynomial.natDegree_map_le _).trans_lt small
  have hn (i : ι) (hi : i ∈ s) : v i≠0 := fun h =>
    yn i hi (kinj (by simpa only [v,map_zero] using h))
  have T (i : ι) (hi : i ∈ s) :
      (F.map k).derivative.eval (z i)*dz i=2*v i*(A.map k).eval (z i) := by
    have U := congrArg k (curve_tangent g W fixed (curve i hi) (graph i hi))
    simpa only [z,dz,v,A,F,Polynomial.derivative_map,Polynomial.eval_map_apply,map_mul,map_ofNat]
      using U
  have zero : ∑ i ∈ s, (z i)^j*(dz i/(2*v i))=0 := by
    have hh : (X^j*A.map k).degree<(s.card:WithBot ℕ) :=
      degree_le_natDegree.trans_lt
        (by exact_mod_cast (show (X^j*A.map k).natDegree<s.card by omega))
    have top : (X^j*A.map k).coeff (s.card-1)=0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [sum_velocities_eq_coeff s z v dz zi c0 H _ j hh hn T,top,zero_div]
  apply kinj
  rw [map_sum,map_zero,←zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [←mul_div_assoc]
  apply (eq_div_iff (mul_ne_zero (by norm_num) (hn i hi))).mpr
  have B := congrArg k (pullback i hi)
  simpa only [z,v,dz,map_mul,map_pow,map_ofNat,mul_comm (2*v i)] using B

section Formal

variable {K ι : Type*} [Field K] [CharZero K] [DecidableEq ι]

local instance formalCharZero : CharZero K⟦X⟧ :=
  charZero_of_injective_ringHom (f := (PowerSeries.C (R:=K))) PowerSeries.C_injective

noncomputable local instance formalDifferential : Differential K⟦X⟧ := by
  letI : Algebra ℤ K⟦X⟧ := Ring.toIntAlgebra _
  refine ⟨{ toFun := PowerSeries.derivative K
            map_add' := fun a b => map_add (PowerSeries.derivative K) a b
            map_smul' := fun n x => map_zsmul (PowerSeries.derivative K) n x
            map_one_eq_zero' := PowerSeries.derivative_one
            leibniz' := fun a b => (PowerSeries.derivative K).leibniz a b }⟩

omit [CharZero K] in
private theorem constant_polynomial_fixed (g : K[X]) :
    Differential.mapCoeffs (g.map (PowerSeries.C (R:=K)))=0 := by
  apply Polynomial.ext
  intro n
  simp only [Differential.coeff_mapCoeffs,Polynomial.coeff_map,Polynomial.coeff_zero]
  change PowerSeries.derivative K (PowerSeries.C (g.coeff n))=0
  exact PowerSeries.derivative_C

/-- Formal Abel identity for the normalized local primitives. The inputs are
the moving roots, their graph and curve equations, and the individual pullback
equations of the differential. The identity follows by summing derivatives
and then comparing the constant terms. -/
theorem sum_normalized_primitives_zero (s : Finset ι)
    (x y primitive : ι → K⟦X⟧) (inj : Set.InjOn x s) (g₀ : K[X]) (W : K⟦X⟧[X])
    {c : K⟦X⟧} (cne : c≠0)
    (split : g₀.map (PowerSeries.C (R:=K))-W^2=C c*Lagrange.nodal s x)
    (j : ℕ) (small : (X^j*Differential.mapCoeffs W).natDegree+1<s.card)
    (yn : ∀ i ∈ s, y i≠0)
    (curve : ∀ i ∈ s, (y i)^2=(g₀.map (PowerSeries.C (R:=K))).eval (x i))
    (graph : ∀ i ∈ s, y i=W.eval (x i))
    (center : ∀ i ∈ s, (primitive i).constantCoeff=0)
    (pullback : ∀ i ∈ s,
      2*y i*PowerSeries.derivative K (primitive i)=(x i)^j*PowerSeries.derivative K (x i)) :
    ∑ i ∈ s, primitive i=0 := by
  apply PowerSeries.derivative.ext
  · rw [map_sum,map_zero]
    exact sum_pullbacks_zero s x y (fun i => PowerSeries.derivative K (primitive i))
      inj _ W (constant_polynomial_fixed g₀) cne split j small yn curve graph pullback
  · rw [map_sum,map_zero]
    exact Finset.sum_eq_zero center

/-- Every formal coefficient has its unique normalized formal primitive
over the characteristic-zero field. -/
noncomputable def integrate (B : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.mk (fun n => if n=0 then 0 else B.coeff (n-1)/(n:K))

omit [CharZero K] in
@[simp] theorem integrate_constant (B : K⟦X⟧) : (integrate B).constantCoeff=0 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [integrate]

@[simp] theorem derivative_integrate (B : K⟦X⟧) :
    PowerSeries.derivative K (integrate B)=B := by
  ext n
  rw [PowerSeries.coeff_derivative,integrate,PowerSeries.coeff_mk,
    if_neg (by omega : n+1≠0),Nat.add_sub_cancel]
  have nz : ((n+1:ℕ):K)≠0 := by exact_mod_cast (show n+1≠0 by omega)
  simpa only [Nat.cast_add,Nat.cast_one] using div_mul_cancel₀ (PowerSeries.coeff n B) nz

/-- Substitution of a local coordinate preserves its normalized primitive
and gives the usual pullback of its derivative. -/
theorem integrate_subst_at_origin (B q : K⟦X⟧) (q0 : q.constantCoeff=0) :
    ((integrate B).subst q).constantCoeff=0 ∧
      PowerSeries.derivative K ((integrate B).subst q) =
        B.subst q*PowerSeries.derivative K q := by
  refine ⟨PowerSeries.constantCoeff_subst_eq_zero q0 _ (integrate_constant B),?_⟩
  rw [PowerSeries.derivative_subst (.of_constantCoeff_zero q0),derivative_integrate]

/-- Conjugating a point of the hyperelliptic curve reverses its normalized
primitive in the same parameter. -/
theorem conjugate_primitive_neg {x y U V : K⟦X⟧} (hy : y≠0) (j : ℕ)
    (U0 : U.constantCoeff=0) (V0 : V.constantCoeff=0)
    (hU : 2*y*PowerSeries.derivative K U=x^j*PowerSeries.derivative K x)
    (hV : 2*(-y)*PowerSeries.derivative K V=x^j*PowerSeries.derivative K x) :
    V= -U := by
  apply PowerSeries.derivative.ext
  · rw [map_neg]
    have two : (2:K⟦X⟧)≠0 := by
      intro h
      have e : (2:K)=0 := by
        simpa only [map_ofNat,map_zero] using (congrArg (PowerSeries.constantCoeff (R:=K)) h)
      exact (by norm_num : (2:K)≠0) e
    apply mul_left_cancel₀ (mul_ne_zero two hy)
    linear_combination hU-hV
  · rw [map_neg,U0,V0,neg_zero]

/-- For the Cantor partition, the zero trace on input nodes and the complement
is the equality of the input primitive sums with the conjugated output sum. -/
theorem partition_primitives_additive (s t : Finset ι) (disjoint : Disjoint s t)
    (x y U V : ι → K⟦X⟧) (j : ℕ)
    (trace : ∑ i ∈ s∪t, U i=0)
    (yn : ∀ i ∈ t, y i≠0)
    (U0 : ∀ i ∈ t, (U i).constantCoeff=0) (V0 : ∀ i ∈ t, (V i).constantCoeff=0)
    (hU : ∀ i ∈ t, 2*y i*PowerSeries.derivative K (U i)=(x i)^j*PowerSeries.derivative K (x i))
    (hV : ∀ i ∈ t, 2*(-y i)*PowerSeries.derivative K (V i)=(x i)^j*PowerSeries.derivative K (x i)) :
    (∑ i ∈ s, U i)=∑ i ∈ t, V i := by
  have R : (∑ i ∈ t, V i)= -(∑ i ∈ t, U i) := by
    rw [←Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi =>
      conjugate_primitive_neg (yn i hi) j (U0 i hi) (V0 i hi) (hU i hi) (hV i hi)
  rw [R]
  exact eq_neg_of_add_eq_zero_left (by simpa only [Finset.sum_union disjoint] using trace)

end Formal

#print axioms sum_normalized_primitives_zero
#print axioms derivative_integrate
#print axioms partition_primitives_additive

end MagicSquareCenter.MixedChabautyAbel
