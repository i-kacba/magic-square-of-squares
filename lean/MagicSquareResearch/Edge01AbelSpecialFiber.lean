import MagicSquareResearch.Edge01AbelDiskMap
import MagicSquareResearch.MixedAbelSpecialization
import Mathlib.Algebra.Polynomial.Degree.Units

/-! The integral and special fibers of the actual 01 curve. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre

open Polynomial Edge01SquareDisk
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]

abbrev Coordinate (S : Type*) [CommRing S] :=
  QuadraticAlgebra S[X] (curvePolynomial S) 0

def base {S : Type*} [CommRing S] : S[X] →+* Coordinate S := algebraMap S[X] (Coordinate S)
def Y {S : Type*} [CommRing S] : Coordinate S := QuadraticAlgebra.omega

@[simp] theorem base_re {S : Type*} [CommRing S] (p : S[X]) : (base p).re=p := rfl
@[simp] theorem base_im {S : Type*} [CommRing S] (p : S[X]) : (base p).im=0 := rfl

theorem degree {S : Type*} [CommRing S] (h : (4620:S)≠0) :
    (curvePolynomial S).natDegree=5 := by
  have E : curvePolynomial S =
      Polynomial.C (4620:S)*X^5-Polynomial.C 9651*X^3+Polynomial.C 5040*X := by
    unfold curvePolynomial
    simp only [map_ofNat]
    ring
  rw [E]
  compute_degree!

def coefficientMap {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) :
    Coordinate S →+* Coordinate T where
  toFun z := ⟨z.re.map f,z.im.map f⟩
  map_zero' := by ext <;> simp
  map_one' := QuadraticAlgebra.ext (Polynomial.map_one f) (Polynomial.map_zero f)
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp [Cantor.map_curve]

@[simp] theorem map_re {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (z : Coordinate S) :
    (coefficientMap f z).re=z.re.map f := rfl

@[simp] theorem map_im {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (z : Coordinate S) :
    (coefficientMap f z).im=z.im.map f := rfl

@[simp] theorem map_base {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (p : S[X]) :
    coefficientMap f (base p)=base (p.map f) := by ext <;> simp

@[simp] theorem map_Y {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) :
    coefficientMap f (Y:Coordinate S)=Y := by ext <;> simp [Y]

theorem coefficientMap_injective {S T : Type*} [CommRing S] [CommRing T]
    {f : S →+* T} (hf : Function.Injective f) : Function.Injective (coefficientMap f) := by
  intro a b e
  exact QuadraticAlgebra.ext
    (Polynomial.map_injective f hf (congrArg QuadraticAlgebra.re e))
    (Polynomial.map_injective f hf (congrArg QuadraticAlgebra.im e))

abbrev Integral := Coordinate O
abbrev Generic := Coordinate K
abbrev Special := Coordinate (ZMod 43)

instance : IsDomain Integral := coordinate_domain (by rw [degree (by norm_num : (4620:O)≠0)]; decide)
instance : IsDomain Generic := coordinate_domain (by rw [degree (by norm_num : (4620:K)≠0)]; decide)
instance : IsDomain Special := coordinate_domain
  (by rw [degree (by decide : (4620:ZMod 43)≠0)]; decide)

def reduction : Integral →+* Special := coefficientMap reduce43
def prime : Integral := base (C (43:O))

theorem prime_ne_zero : prime≠0 := by
  intro h
  have E := congrArg (fun z : Integral => z.re.coeff 0) h
  norm_num [prime] at E

private theorem reduction_poly_ker (a : O[X]) :
    a.map reduce43=0 ↔ C (43:O)∣a := by
  rw [C_dvd_iff_dvd_coeff]
  have atCoeff (i : ℕ) : reduce43 (a.coeff i)=0 ↔ (43:O)∣a.coeff i := by
    rw [←RingHom.mem_ker,reduce43,PadicInt.ker_toZMod,
      PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
    rfl
  constructor
  · intro h i
    apply (atCoeff i).mp
    simpa only [coeff_map,coeff_zero] using congrArg (fun z : (ZMod 43)[X] => z.coeff i) h
  · intro h
    ext i
    rw [coeff_map,coeff_zero]
    exact (atCoeff i).mpr (h i)

theorem reduction_kernel : RingHom.ker reduction=Ideal.span {prime} := by
  ext z
  rw [RingHom.mem_ker,Ideal.mem_span_singleton]
  change coefficientMap reduce43 z=0 ↔ algebraMap O[X] Integral (C 43)∣z
  rw [QuadraticAlgebra.algebraMap_dvd_iff]
  constructor
  · intro h
    exact ⟨(reduction_poly_ker _).mp (congrArg QuadraticAlgebra.re h),
      (reduction_poly_ker _).mp (congrArg QuadraticAlgebra.im h)⟩
  · rintro ⟨h₁,h₂⟩
    exact QuadraticAlgebra.ext ((reduction_poly_ker _).mpr h₁) ((reduction_poly_ker _).mpr h₂)

private theorem norm_degree_of_im_ne_zero {z : Special} (hz : z.im≠0) : 5≤z.norm.natDegree := by
  have E : z.norm=z.re^2-curvePolynomial (ZMod 43)*z.im^2 := by
    simp only [QuadraticAlgebra.norm_def,zero_mul,add_zero]
    ring
  have g : curvePolynomial (ZMod 43)≠0 := by
    intro h
    have d := degree (by decide : (4620:ZMod 43)≠0)
    rw [h,natDegree_zero] at d
    contradiction
  have d : (curvePolynomial (ZMod 43)*z.im^2).natDegree=5+2*z.im.natDegree := by
    rw [natDegree_mul g (pow_ne_zero 2 hz),degree (by decide : (4620:ZMod 43)≠0),natDegree_pow]
  have r : (z.re^2).natDegree=2*z.re.natDegree := natDegree_pow _ _
  rcases lt_trichotomy (z.re^2).natDegree (curvePolynomial (ZMod 43)*z.im^2).natDegree with h|h|h
  · rw [E,natDegree_sub_eq_right_of_natDegree_lt h,d]
    omega
  · omega
  · rw [E,natDegree_sub_eq_left_of_natDegree_lt h]
    omega

theorem special_unit_constant {z : Special} (h : IsUnit z) :
    ∃ c : ZMod 43, c≠0 ∧ z=base (C c) := by
  have N := Polynomial.natDegree_eq_zero_of_isUnit
    (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp h)
  have iz : z.im=0 := by
    by_contra hn
    have d := norm_degree_of_im_ne_zero hn
    omega
  have E : z.norm=z.re^2 := by simp [QuadraticAlgebra.norm_def,iz,pow_two]
  rw [E,natDegree_pow] at N
  have hz : z.re.natDegree=0 := by omega
  refine ⟨z.re.coeff 0,?_,QuadraticAlgebra.ext (eq_C_of_natDegree_eq_zero hz) iz⟩
  intro e
  have zr : z.re=0 := by rw [eq_C_of_natDegree_eq_zero hz,e,map_zero]
  exact h.ne_zero (QuadraticAlgebra.ext zr iz)

def chart {S : Type*} [CommRing S] (u v : S[X]) : Ideal (Coordinate S) :=
  Ideal.span {base u,Y-base v}

theorem map_chart {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) (u v : S[X]) :
    (chart u v).map (coefficientMap f)=chart (u.map f) (v.map f) := by
  simp only [chart,Ideal.map_span,Set.image_pair,map_base,map_Y,map_sub]

#print axioms reduction_kernel
#print axioms special_unit_constant

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre
