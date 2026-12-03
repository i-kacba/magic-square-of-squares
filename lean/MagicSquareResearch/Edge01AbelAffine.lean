import MagicSquareResearch.Edge01SquareDiskForms
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Tactic.ComputeDegree

/-! The affine 01 ring and its invertible ordinary point ideals. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open Edge01SquareDisk Polynomial
open scoped nonZeroDivisors
noncomputable section

private theorem eq_zero_of_norm_zero {R : Type*} [CommRing R] [IsDomain R]
    {g : R[X]} (odd : Odd g.natDegree) {z : QuadraticAlgebra R[X] g 0}
    (h : z.norm=0) : z=0 := by
  have E : z.re^2=g*z.im^2 := by
    simp only [QuadraticAlgebra.norm_def,zero_mul,add_zero] at h
    linear_combination h
  have gn : g≠0 := by
    intro q
    subst g
    simp at odd
  have im0 : z.im=0 := by
    by_contra hn
    have H := congrArg natDegree E
    rw [natDegree_pow,natDegree_mul gn (pow_ne_zero _ hn),natDegree_pow] at H
    obtain ⟨k,hk⟩ := odd
    omega
  have re0 : z.re=0 := by
    have H : z.re^2=0 := by simpa [im0] using E
    exact (mul_eq_zero.mp (by simpa only [pow_two] using H)).elim id id
  exact QuadraticAlgebra.ext re0 im0

/-- An odd degree prevents the polynomial norm from vanishing off zero. -/
theorem coordinate_domain {R : Type*} [CommRing R] [IsDomain R] {g : R[X]}
    (odd : Odd g.natDegree) : IsDomain (QuadraticAlgebra R[X] g 0) := by
  let : NoZeroDivisors (QuadraticAlgebra R[X] g 0) :=
    ⟨fun {a b} h => by
      have N := congrArg (QuadraticAlgebra.norm (a := g) (b := 0)) h
      rw [map_mul,QuadraticAlgebra.norm_zero] at N
      exact (mul_eq_zero.mp N).imp (eq_zero_of_norm_zero odd) (eq_zero_of_norm_zero odd)⟩
  exact NoZeroDivisors.to_isDomain _

abbrev Affine := QuadraticAlgebra ℚ[X] (curvePolynomial ℚ) 0

theorem curve_degree : (curvePolynomial ℚ).natDegree=5 := by
  unfold curvePolynomial
  compute_degree!

instance : IsDomain Affine := coordinate_domain (by rw [curve_degree]; decide)

abbrev FunctionField := FractionRing Affine
abbrev IdealUnit := (FractionalIdeal Affine⁰ FunctionField)ˣ
abbrev DivisorClass := Additive (ClassGroup Affine)

def base : ℚ[X] →+* Affine := algebraMap ℚ[X] Affine
def ordinate : Affine := QuadraticAlgebra.omega

private theorem base_ne_zero {f : ℚ[X]} (h : f≠0) : base f≠0 := by
  intro z
  exact h (QuadraticAlgebra.algebraMap_injective (z.trans (map_zero base).symm))

private theorem ordinate_square : ordinate*ordinate=base (curvePolynomial ℚ) :=
  QuadraticAlgebra.omega_mul_omega_eq_mk

def pointIdeal (x y : ℚ) : Ideal Affine :=
  Ideal.span {base (X-C x),ordinate-base (C y)}

private theorem product_point_conjugate {x y : ℚ} (curve : y^2=(curvePolynomial ℚ).eval x)
    (yn : y≠0) :
    pointIdeal x y * pointIdeal x (-y)=Ideal.span {base (X-C x)} := by
  obtain ⟨Q,hQ⟩ := (X_sub_C_dvd_sub_C_eval :
    X-C x ∣ curvePolynomial ℚ-C ((curvePolynomial ℚ).eval x))
  rw [←curve] at hQ
  let a := base (X-C x)
  let t := ordinate-base (C y)
  let s := ordinate+base (C y)
  have f : t*s=a*base Q := by
    change (ordinate-base (C y))*(ordinate+base (C y))=_
    calc
      _ = ordinate*ordinate-(base (C y))^2 := by ring
      _ = _ := by rw [ordinate_square,←map_pow,←map_sub,←map_pow,hQ,map_mul]
  have rewrite : pointIdeal x y * pointIdeal x (-y)=
      (Ideal.span {a,t}:Ideal Affine)*Ideal.span {a,s} := by
    simp only [pointIdeal,map_neg,sub_neg_eq_add,a,t,s]
  rw [rewrite]
  apply le_antisymm
  · rw [Ideal.span_pair_mul_span_pair]
    apply Ideal.span_le.mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
    · exact Ideal.mem_span_singleton.mpr (dvd_mul_left _ _)
    · exact Ideal.mem_span_singleton.mpr ⟨_,f⟩
  · let I := (Ideal.span {a,t}:Ideal Affine)*Ideal.span {a,s}
    have as' : a*s∈I := Ideal.mul_mem_mul (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp))
    have ta' : t*a∈I := Ideal.mul_mem_mul (Ideal.subset_span (by simp))
      (Ideal.subset_span (by simp))
    have mem : a*base (C (2*y))∈I := by
      convert I.sub_mem as' ta' using 1
      simp only [t,s,map_mul,map_ofNat]
      ring
    have U : IsUnit (base (C (2*y))) :=
      (isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) yn)).map (base.comp C)
    obtain ⟨u,eu⟩ := U
    apply (Ideal.span_singleton_le_iff_mem I).mpr
    have hz := I.mul_mem_left (↑u⁻¹:Affine) mem
    rwa [←eu,show (↑u⁻¹:Affine)*(a* ↑u)=a by
      rw [mul_left_comm,Units.inv_mul,mul_one]] at hz

private theorem principal_isUnit {a : Affine} (h : a≠0) :
    IsUnit ((Ideal.span {a}:Ideal Affine):FractionalIdeal Affine⁰ FunctionField) := by
  let f : FunctionFieldˣ := Units.mk0 (algebraMap Affine FunctionField a)
    (by simpa only [map_zero] using (IsFractionRing.injective Affine FunctionField).ne h)
  refine ⟨toPrincipalIdeal Affine FunctionField f,?_⟩
  rw [coe_toPrincipalIdeal]
  exact (FractionalIdeal.coeIdeal_span_singleton a).symm

def ordinaryIdeal {x y : ℚ} (curve : y^2=(curvePolynomial ℚ).eval x) (yn : y≠0) : IdealUnit :=
  (show IsUnit ((pointIdeal x y):FractionalIdeal Affine⁰ FunctionField) from by
    apply isUnit_of_mul_isUnit_left (y := ((pointIdeal x (-y)):FractionalIdeal Affine⁰ FunctionField))
    rw [←FractionalIdeal.coeIdeal_mul,product_point_conjugate curve yn]
    exact principal_isUnit (base_ne_zero (X_sub_C_ne_zero x))).unit

theorem ordinaryIdeal_value {x y : ℚ} (curve : y^2=(curvePolynomial ℚ).eval x) (yn : y≠0) :
    (ordinaryIdeal curve yn : FractionalIdeal Affine⁰ FunctionField)=pointIdeal x y :=
  IsUnit.unit_spec _

#print axioms coordinate_domain
#print axioms ordinaryIdeal_value

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel

