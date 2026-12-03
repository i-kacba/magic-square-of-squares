import Mathlib.RingTheory.Localization.FractionRing
import MagicSquareResearch.MixedCantorLogPadic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Tactic.ComputeDegree

/-! The integral and special affine models at seven, and the units of the special model. -/
namespace MagicSquareCenter.MixedAbelSpecialization

open Polynomial
noncomputable section

def modelPolynomial (R : Type*) [CommRing R] : R[X] :=
  (X : R[X])^5-C 16*X^4+C 126*X^3+C 80*X^2+X

abbrev Coordinate (R : Type*) [CommRing R] := QuadraticAlgebra R[X] (modelPolynomial R) 0

def base {R : Type*} [CommRing R] : R[X] →+* Coordinate R := algebraMap R[X] (Coordinate R)
def Y {R : Type*} [CommRing R] : Coordinate R := QuadraticAlgebra.omega

@[simp] theorem base_re {R : Type*} [CommRing R] (a : R[X]) : (base a).re = a := rfl
@[simp] theorem base_im {R : Type*} [CommRing R] (a : R[X]) : (base a).im = 0 := rfl

theorem modelPolynomial_degree (R : Type*) [CommRing R] [Nontrivial R] :
    (modelPolynomial R).natDegree = 5 := by
  unfold modelPolynomial
  compute_degree!

@[simp] theorem map_modelPolynomial {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) :
    (modelPolynomial R).map f = modelPolynomial T := by
  simp [modelPolynomial,map_ofNat]

def coefficientMap {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) :
    Coordinate R →+* Coordinate T where
  toFun z := ⟨z.re.map f,z.im.map f⟩
  map_zero' := by ext <;> simp
  map_one' := QuadraticAlgebra.ext (Polynomial.map_one f) (Polynomial.map_zero f)
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

@[simp] theorem coefficientMap_re {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (z : Coordinate R) :
    (coefficientMap f z).re = z.re.map f := rfl

@[simp] theorem coefficientMap_im {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (z : Coordinate R) :
    (coefficientMap f z).im = z.im.map f := rfl

@[simp] theorem coefficientMap_base {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (a : R[X]) :
    coefficientMap f (base a) = base (a.map f) := by ext <;> simp

@[simp] theorem coefficientMap_Y {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T) :
    coefficientMap f (Y : Coordinate R) = Y := by ext <;> simp [Y]

theorem coefficientMap_injective {R T : Type*} [CommRing R] [CommRing T]
    {f : R →+* T} (hf : Function.Injective f) : Function.Injective (coefficientMap f) := by
  intro a b h
  apply QuadraticAlgebra.ext
  · exact Polynomial.map_injective f hf (congrArg QuadraticAlgebra.re h)
  · exact Polynomial.map_injective f hf (congrArg QuadraticAlgebra.im h)

private theorem norm_degree_of_im_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    {z : Coordinate R} (hz : z.im ≠ 0) : 5 ≤ z.norm.natDegree := by
  have E : z.norm = z.re^2 - modelPolynomial R*z.im^2 := by
    simp only [QuadraticAlgebra.norm_def,zero_mul,add_zero]
    ring
  have g : modelPolynomial R ≠ 0 := by
    intro h
    have d := modelPolynomial_degree R
    rw [h,natDegree_zero] at d
    contradiction
  have d : (modelPolynomial R*z.im^2).natDegree = 5+2*z.im.natDegree := by
    rw [natDegree_mul g (pow_ne_zero 2 hz), modelPolynomial_degree, natDegree_pow]
  have r : (z.re^2).natDegree = 2*z.re.natDegree := natDegree_pow _ _
  rcases lt_trichotomy (z.re^2).natDegree (modelPolynomial R*z.im^2).natDegree with h|h|h
  · rw [E, natDegree_sub_eq_right_of_natDegree_lt h, d]
    omega
  · omega
  · rw [E, natDegree_sub_eq_left_of_natDegree_lt h]
    omega

private theorem eq_zero_of_norm_zero {R : Type*} [CommRing R] [IsDomain R]
    {z : Coordinate R} (h : z.norm = 0) : z = 0 := by
  have iz : z.im = 0 := by
    by_contra hn
    have d := norm_degree_of_im_ne_zero hn
    rw [h,natDegree_zero] at d
    omega
  have rz : z.re = 0 := by
    have H : z.re^2 = 0 := by simpa [QuadraticAlgebra.norm_def,iz,pow_two] using h
    rw [pow_two] at H
    exact (mul_eq_zero.mp H).elim id id
  exact QuadraticAlgebra.ext rz iz

instance coordinateDomain (R : Type*) [CommRing R] [IsDomain R] :
    IsDomain (Coordinate R) := by
  let : NoZeroDivisors (Coordinate R) :=
    ⟨fun {x y} h => by
      have N := congrArg (QuadraticAlgebra.norm (a := modelPolynomial R) (b := 0)) h
      rw [map_mul,QuadraticAlgebra.norm_zero] at N
      exact (mul_eq_zero.mp N).imp eq_zero_of_norm_zero eq_zero_of_norm_zero⟩
  exact NoZeroDivisors.to_isDomain _

/-- On the odd-degree affine model, all units are nonzero constants. -/
theorem coordinate_unit_constant {k : Type*} [Field k]
    {z : Coordinate k} (h : IsUnit z) :
    ∃ c : k, c ≠ 0 ∧ z = base (C c) := by
  have N := Polynomial.natDegree_eq_zero_of_isUnit
    (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp h)
  have iz : z.im = 0 := by
    by_contra hn
    have d := norm_degree_of_im_ne_zero hn
    omega
  have E : z.norm = z.re^2 := by simp [QuadraticAlgebra.norm_def,iz,pow_two]
  rw [E,natDegree_pow] at N
  have hz : z.re.natDegree = 0 := by omega
  refine ⟨z.re.coeff 0, ?_, QuadraticAlgebra.ext (eq_C_of_natDegree_eq_zero hz) iz⟩
  intro e
  have zr : z.re = 0 := by rw [eq_C_of_natDegree_eq_zero hz, e, map_zero]
  exact h.ne_zero (QuadraticAlgebra.ext zr iz)

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

abbrev Integral := Coordinate ℤ_[7]
abbrev Special := Coordinate (ZMod 7)
abbrev Generic := Coordinate ℚ_[7]

def reduction : Integral →+* Special := coefficientMap MixedCantorLog.residue7

def uniformizer : Integral := base (C 7)

theorem uniformizer_ne_zero : uniformizer ≠ 0 := by
  intro h
  have E := congrArg (fun z : Integral => z.re.coeff 0) h
  norm_num [uniformizer] at E

private theorem reduction_poly_ker (a : ℤ_[7][X]) :
    a.map MixedCantorLog.residue7 = 0 ↔ C (7 : ℤ_[7]) ∣ a := by
  rw [C_dvd_iff_dvd_coeff]
  have atCoeff (i : ℕ) : MixedCantorLog.residue7 (a.coeff i) = 0 ↔ (7 : ℤ_[7]) ∣ a.coeff i := by
    rw [← RingHom.mem_ker, MixedCantorLog.residue7, PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton]
    rfl
  constructor
  · intro h i
    apply (atCoeff i).mp
    simpa only [coeff_map,coeff_zero] using congrArg (fun z : (ZMod 7)[X] => z.coeff i) h
  · intro h
    ext i
    rw [coeff_map, coeff_zero]
    exact (atCoeff i).mpr (h i)

/-- The coefficient reduction has exactly the vertical prime as its kernel. -/
theorem reduction_kernel : RingHom.ker reduction = Ideal.span {uniformizer} := by
  ext z
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  change coefficientMap MixedCantorLog.residue7 z = 0 ↔
    algebraMap ℤ_[7][X] Integral (C 7) ∣ z
  rw [QuadraticAlgebra.algebraMap_dvd_iff]
  constructor
  · intro h
    exact ⟨(reduction_poly_ker _).mp (congrArg QuadraticAlgebra.re h),
      (reduction_poly_ker _).mp (congrArg QuadraticAlgebra.im h)⟩
  · rintro ⟨h₁,h₂⟩
    exact QuadraticAlgebra.ext ((reduction_poly_ker _).mpr h₁) ((reduction_poly_ker _).mpr h₂)

/-- Associated nonzero specializations give a nonzero constant ratio in
the function field of the special fibre. -/
theorem special_ratio_constant {a b : Special} (hb : b ≠ 0) (h : Associated a b) :
    ∃ c : ZMod 7, c ≠ 0 ∧
      algebraMap Special (FractionRing Special) a / algebraMap Special (FractionRing Special) b =
        algebraMap Special (FractionRing Special) (base (C c)) := by
  obtain ⟨u,hu⟩ := h.symm
  obtain ⟨c,hc,eq⟩ := coordinate_unit_constant u.isUnit
  refine ⟨c,hc,((eq_div_iff ?_).mpr ?_).symm⟩
  · simpa only [map_zero] using (IsFractionRing.injective Special (FractionRing Special)).ne hb
  · rw [←map_mul, mul_comm, ←eq, hu]

#print axioms coordinate_unit_constant
#print axioms reduction_kernel

end
end MagicSquareCenter.MixedAbelSpecialization

