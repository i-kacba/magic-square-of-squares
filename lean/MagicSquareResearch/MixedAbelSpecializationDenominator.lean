import MagicSquareResearch.MixedAbelSpecializationCoefficients
import Mathlib.Algebra.Polynomial.Div
import MagicSquareResearch.MixedChabautyDiskCharts

/-! A primitive denominator remains primitive in a formal parameter chart. -/
namespace MagicSquareCenter.MixedAbelSpecialization

open Polynomial MixedCantorLog
open scoped PowerSeries
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "k" => ZMod 7
local notation "redSeries" => PowerSeries.map residue7

private theorem aeval_zero_constant_ne_zero {F : Type*} [Field F] {z : F⟦X⟧}
    (z0 : z.constantCoeff = 0) (zn : z ≠ 0) {p : F[X]} (pn : p ≠ 0) : aeval z p ≠ 0 := by
  classical
  have E : ∃ n : ℕ, p.coeff n ≠ 0 := by
    by_contra! h
    apply pn
    ext n
    simpa only [coeff_zero] using h n
  let n := Nat.find E
  have clear : (X : F[X])^n ∣ p := X_pow_dvd_iff.mpr (fun j hj => Classical.not_not.mp (Nat.find_min E hj))
  obtain ⟨q,hq⟩ := clear
  have coeff : p.coeff n = q.coeff 0 := by
    rw [hq]
    simpa only [zero_add] using coeff_X_pow_mul q n 0
  have c0 : q.coeff 0 ≠ 0 := coeff ▸ Nat.find_spec E
  let c : F⟦X⟧ →ₐ[F] F :=
    { toRingHom := PowerSeries.constantCoeff
      commutes' := fun r => by change (PowerSeries.C r).constantCoeff=r; simp }
  have eq : (aeval z q).constantCoeff = q.coeff 0 := by
    change c (aeval z q) = q.coeff 0
    rw [←aeval_algHom_apply c z,show c z=0 from z0]
    simp [coeff_zero_eq_eval_zero]
  have nz : aeval z q ≠ 0 := by
    intro h
    rw [h,map_zero] at eq
    exact c0 eq.symm
  rw [hq,map_mul,map_pow,aeval_X]
  exact mul_ne_zero (pow_ne_zero _ zn) nz

private theorem aeval_nonconstant_injective {F : Type*} [Field F] {z : F⟦X⟧}
    (nz : z ≠ PowerSeries.C z.constantCoeff) :
    Function.Injective (aeval z : F[X] →ₐ[F] F⟦X⟧) := by
  let c := z.constantCoeff
  let w := z-PowerSeries.C c
  have w0 : w.constantCoeff=0 := by simp [w,c]
  have wn : w≠0 := sub_ne_zero.mpr nz
  let shift := algEquivAevalXAddC c
  have S (p : F[X]) : aeval w (shift p) = aeval z p := by
    change aeval w (p.comp (X+C c)) = aeval z p
    rw [aeval_comp,map_add,aeval_X,aeval_C,PowerSeries.algebraMap_eq]
    simp [w]
  intro p q eq
  by_contra ne
  have P : shift (p-q) ≠ 0 := by
    intro h
    apply ne
    exact sub_eq_zero.mp (shift.injective (by simpa only [map_zero] using h))
  have Z : aeval w (shift (p-q))=0 := by
    rw [S,map_sub,eq,sub_self]
  exact aeval_zero_constant_ne_zero w0 wn P Z

theorem reduction_aeval (x : O⟦X⟧) (f : O[X]) :
    redSeries (aeval x f) = aeval (redSeries x) (f.map residue7) := by
  simp only [aeval_def,PowerSeries.algebraMap_eq,hom_eval₂,eval₂_map]
  have h : (redSeries : O⟦X⟧ →+* k⟦X⟧).comp PowerSeries.C =
      (PowerSeries.C : k →+* k⟦X⟧).comp residue7 := by
    apply RingHom.ext
    intro a
    exact PowerSeries.map_C residue7 a
  rw [h]

private theorem norm_polynomial_ne_zero {F : Type*} [Field F] {g p q : F[X]}
    (deg : g.natDegree = 5) (nonzero : p≠0 ∨ q≠0) : p^2-g*q^2 ≠ 0 := by
  intro h
  have e := sub_eq_zero.mp h
  by_cases q0 : q=0
  · have pn := nonzero.resolve_right (not_not_intro q0)
    exact pow_ne_zero 2 pn (by simpa [q0] using e)
  · have gn : g≠0 := by
      intro hz
      rw [hz,natDegree_zero] at deg
      contradiction
    have d := congrArg natDegree e
    rw [natDegree_mul gn (pow_ne_zero 2 q0),deg,natDegree_pow,natDegree_pow] at d
    omega

/-- The nonzero residue criterion in the form required by Weierstrass
preparation. Here the two input polynomials are the actual coordinates of
the denominator in the chosen affine equation. -/
theorem chart_denominator_nonzero {g p q : O[X]} {x y : O⟦X⟧}
    (deg : (g.map residue7).natDegree=5) (eq : y^2 = aeval x g)
    (xn : redSeries x ≠ PowerSeries.C (redSeries x).constantCoeff)
    (pq : p.map residue7≠0 ∨ q.map residue7≠0) :
    PowerSeries.map (IsLocalRing.residue O) (aeval x p+aeval x q*y) ≠ 0 := by
  let B := aeval x p+aeval x q*y
  suffices hrs : redSeries B ≠ 0 by
    intro hz
    apply hrs
    ext i
    rw [PowerSeries.coeff_map,map_zero,←RingHom.mem_ker,residue7,PadicInt.ker_toZMod]
    have C := congrArg (PowerSeries.coeff i) hz
    rw [PowerSeries.coeff_map,map_zero] at C
    exact (IsLocalRing.residue_eq_zero_iff _).mp C
  have eq' : (redSeries y)^2 = aeval (redSeries x) (g.map residue7) := by
    simpa only [map_pow,reduction_aeval] using congrArg redSeries eq
  have N : aeval (redSeries x) ((p.map residue7)^2-g.map residue7*(q.map residue7)^2) ≠ 0 := by
    simpa only [map_zero] using
      (aeval_nonconstant_injective xn).ne (norm_polynomial_ne_zero deg pq)
  intro h
  have E : aeval (redSeries x) (p.map residue7)+
      aeval (redSeries x) (q.map residue7)*redSeries y = 0 := by
    simpa only [B,map_add,map_mul,reduction_aeval] using h
  apply N
  simp only [map_sub,map_mul,map_pow]
  linear_combination
    E*(aeval (redSeries x) (p.map residue7)-aeval (redSeries x) (q.map residue7)*redSeries y) +
    (aeval (redSeries x) (q.map residue7))^2*eq'

theorem parameter_nonconstant_of_reduced_ordinate {g : O[X]} {x y : O⟦X⟧}
    (eq : y^2 = aeval x g) (yr : redSeries y = PowerSeries.X) :
    redSeries x ≠ PowerSeries.C (redSeries x).constantCoeff := by
  intro h
  have E := congrArg redSeries eq
  rw [map_pow,yr,reduction_aeval,h,PowerSeries.C_eq_algebraMap,
    aeval_algebraMap_apply_eq_algebraMap_eval,PowerSeries.algebraMap_eq] at E
  have H := congrArg (PowerSeries.coeff 2) E
  simp at H

theorem parameter_nonconstant_of_ordinate {g : O[X]} {x : O⟦X⟧}
    (eq : (PowerSeries.X : O⟦X⟧)^2 = aeval x g) :
    redSeries x ≠ PowerSeries.C (redSeries x).constantCoeff :=
  parameter_nonconstant_of_reduced_ordinate eq (PowerSeries.map_X residue7)

theorem primitive_coordinates {b : Integral} (hb : reduction b≠0) :
    b.re.map residue7≠0 ∨ b.im.map residue7≠0 := by
  by_contra! h
  exact hb (QuadraticAlgebra.ext h.1 h.2)

/-- The actual denominator on an affine parameter chart has nonzero
residue whenever its integral representative survives coefficient reduction. -/
theorem affine_denominator_nonzero {x y : O⟦X⟧} (eq : y^2=aeval x (modelPolynomial O))
    (xn : redSeries x ≠ PowerSeries.C (redSeries x).constantCoeff) {b : Integral}
    (hb : reduction b≠0) :
    (evaluateCoordinates eq b).map (IsLocalRing.residue O)≠0 :=
  chart_denominator_nonzero (by rw [map_modelPolynomial,modelPolynomial_degree])
    eq xn (primitive_coordinates hb)

theorem zero_disk_denominator_nonzero {x : O⟦X⟧}
    (eq : (PowerSeries.X : O⟦X⟧)^2=aeval x (modelPolynomial O))
    {b : Integral} (hb : reduction b≠0) :
    (evaluateCoordinates eq b).map (IsLocalRing.residue O)≠0 :=
  affine_denominator_nonzero eq (parameter_nonconstant_of_ordinate eq) hb

/-- Pull back a single choice of the residue unit to an affine chart. -/
theorem affine_adjusted_numerator {x y : O⟦X⟧} (eq : y^2=aeval x (modelPolynomial O))
    {a b d : Integral} {c : Oˣ} (h : a-base (C (c : O))*b=uniformizer*d) :
    evaluateCoordinates eq a - PowerSeries.C (c : O)*evaluateCoordinates eq b =
      PowerSeries.C (7 : O)*evaluateCoordinates eq d := by
  have E := congrArg (evaluateCoordinates eq) h
  simpa only [map_sub,map_mul,uniformizer,evaluateCoordinates_base,aeval_C,
    PowerSeries.algebraMap_eq] using E

/-- The two inputs to the prepared fraction on an affine disk. -/
theorem affine_prepared_inputs {x y : O⟦X⟧} (eq : y^2=aeval x (modelPolynomial O))
    (xn : redSeries x ≠ PowerSeries.C (redSeries x).constantCoeff) {a b : Integral}
    (hb : reduction b≠0) (assoc : Associated (reduction a) (reduction b)) :
    ∃ (c : Oˣ) (N : O⟦X⟧),
      evaluateCoordinates eq a - PowerSeries.C (c : O)*evaluateCoordinates eq b =
        PowerSeries.C (7 : O)*N ∧
      (evaluateCoordinates eq b).map (IsLocalRing.residue O)≠0 := by
  obtain ⟨c,d,h⟩ := subtract_residue_constant assoc
  exact ⟨c,evaluateCoordinates eq d,affine_adjusted_numerator eq h,
    affine_denominator_nonzero eq xn hb⟩

theorem zero_chart_equation {x : O⟦X⟧}
    (eq : aeval x (MixedChabautyDisk.zeroPolynomial O)=(PowerSeries.X : O⟦X⟧)^2) :
    (PowerSeries.X : O⟦X⟧)^2=aeval x (modelPolynomial O) := by
  have E : MixedChabautyDisk.zeroPolynomial O = modelPolynomial O := by
    unfold MixedChabautyDisk.zeroPolynomial modelPolynomial
    simp only [map_ofNat]
    ring
  exact E ▸ eq.symm

theorem zero_chart_prepared_inputs {x : O⟦X⟧}
    (eq : aeval x (MixedChabautyDisk.zeroPolynomial O)=(PowerSeries.X : O⟦X⟧)^2)
    {a b : Integral} (hb : reduction b≠0) (assoc : Associated (reduction a) (reduction b)) :
    ∃ (c : Oˣ) (N : O⟦X⟧),
      evaluateCoordinates (zero_chart_equation eq) a -
        PowerSeries.C (c : O)*evaluateCoordinates (zero_chart_equation eq) b =
          PowerSeries.C (7 : O)*N ∧
      (evaluateCoordinates (zero_chart_equation eq) b).map (IsLocalRing.residue O)≠0 :=
  affine_prepared_inputs (zero_chart_equation eq)
    (parameter_nonconstant_of_ordinate (zero_chart_equation eq)) hb assoc

#print axioms chart_denominator_nonzero
#print axioms zero_disk_denominator_nonzero
#print axioms affine_prepared_inputs
#print axioms zero_chart_prepared_inputs

end
end MagicSquareCenter.MixedAbelSpecialization

