import MagicSquareResearch.MixedAbelSpecialization
import MagicSquareResearch.MixedAbelSpecializationCurve
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! The seven-adic generic ring is the localization of the integral model.
A principal function can be rescaled to a ratio with both residues nonzero. -/
namespace MagicSquareCenter.MixedAbelSpecialization

open Polynomial
open scoped nonZeroDivisors
noncomputable section

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]
private abbrev inc : O →+* K := PadicInt.Coe.ringHom

private theorem scale_coefficient (x : K) :
    ∃ (n : ℕ) (u : O), x*(7 : K)^n = inc u := by
  obtain ⟨a,b,hb,hx⟩ := IsFractionRing.div_surjective O x
  have bn : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  obtain ⟨n,u,eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible bn
    (by simpa using (PadicInt.irreducible_p (p := 7)))
  have Eb : inc b = inc (u : O) * (7 : K)^n := by simpa [map_mul,map_pow,map_ofNat] using congrArg inc eq
  have bn' : inc b ≠ 0 := PadicInt.coe_ne_zero.mpr bn
  refine ⟨n,a*(↑u⁻¹ : O),?_⟩
  apply mul_right_cancel₀ bn'
  rw [←hx]
  change ((inc a / inc b) * (7 : K)^n) * inc b = inc (a*(↑u⁻¹ : O)) * inc b
  rw [mul_right_comm (inc a / inc b),div_mul_cancel₀ _ bn', map_mul, Eb]
  rw [mul_assoc, ←mul_assoc (inc (↑u⁻¹ : O)), ←map_mul, Units.inv_mul, map_one, one_mul]

private theorem map_denom (n : ℕ) :
    (C ((7 : O)^n) : O[X]).map inc = C ((7 : K)^n) := by
  rw [map_C,map_pow,map_ofNat]

private theorem scale_polynomial (f : K[X]) :
    ∃ (n : ℕ) (F : O[X]), f*C ((7 : K)^n) = F.map inc := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨n,a,ha⟩ := hp
    obtain ⟨m,b,hb⟩ := hq
    refine ⟨n+m,a*C ((7 : O)^m)+b*C ((7 : O)^n),?_⟩
    simp only [Polynomial.map_add,Polynomial.map_mul,map_denom,←ha,←hb,pow_add,map_mul]
    ring
  | monomial i x =>
    obtain ⟨n,a,ha⟩ := scale_coefficient x
    exact ⟨n,monomial i a,by rw [monomial_mul_C,map_monomial,ha]⟩

instance genericAlgebra : Algebra Integral Generic :=
  (coefficientMap inc).toAlgebra

private theorem generic_uniformizer : algebraMap Integral Generic uniformizer = base (C (7 : K)) := by
  change coefficientMap inc (base (C (7 : O))) = _
  rw [coefficientMap_base,map_C,map_ofNat]

/-- Passing to the generic affine chart inverts exactly the powers of the
vertical uniformizer. -/
instance genericLocalization : IsLocalization (Submonoid.powers uniformizer) Generic where
  map_units s := by
    obtain ⟨n,eq⟩ := s.property
    change IsUnit (algebraMap Integral Generic (s : Integral))
    rw [←eq,map_pow,generic_uniformizer]
    exact (((isUnit_iff_ne_zero.mpr (by norm_num : (7 : K) ≠ 0)).map C).map base).pow n
  surj z := by
    obtain ⟨n,a,ha⟩ := scale_polynomial z.re
    obtain ⟨m,b,hb⟩ := scale_polynomial z.im
    refine ⟨(⟨a*C ((7 : O)^m),b*C ((7 : O)^n)⟩,
      ⟨uniformizer^(n+m),⟨n+m,rfl⟩⟩),?_⟩
    change z * algebraMap Integral Generic (uniformizer^(n+m)) =
      coefficientMap inc ⟨a*C ((7 : O)^m),b*C ((7 : O)^n)⟩
    rw [map_pow,generic_uniformizer,←map_pow (base : K[X] →+* Generic),←map_pow C]
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul,base_re,base_im,mul_zero,add_zero,coefficientMap_re]
      change z.re*C ((7 : K)^(n+m)) = (a*C ((7 : O)^m)).map inc
      rw [Polynomial.map_mul,map_denom,←ha,pow_add,map_mul,mul_assoc]
    · simp only [QuadraticAlgebra.im_mul,base_re,base_im,mul_zero,zero_mul,zero_add,add_zero,
        coefficientMap_im]
      change z.im*C ((7 : K)^(n+m)) = (b*C ((7 : O)^n)).map inc
      rw [Polynomial.map_mul,map_denom,←hb,pow_add,map_mul]
      ring
  exists_of_eq {x y} h := by
    have eq : x = y := coefficientMap_injective (f:=inc)
      (fun _ _ e => Subtype.ext e) h
    exact ⟨1,by simp [eq]⟩

private theorem uniformizer_nonunit : ¬IsUnit uniformizer := by
  intro h
  have Z : reduction uniformizer = 0 := RingHom.mem_ker.mp
    (reduction_kernel.symm ▸ Ideal.subset_span (Set.mem_singleton uniformizer))
  exact (h.map reduction).ne_zero Z

private theorem primitive_factor {x : Integral} (hx : x ≠ 0) :
    ∃ (n : ℕ) (a : Integral), reduction a ≠ 0 ∧ x = uniformizer^n*a := by
  let : IsNoetherianRing Integral := IsNoetherianRing.of_finite O[X] Integral
  let : WfDvdMonoid Integral := IsNoetherianRing.wfDvdMonoid
  obtain ⟨n,a,H,eq⟩ := WfDvdMonoid.max_power_factor' hx uniformizer_nonunit
  refine ⟨n,a,fun h => H ?_,eq⟩
  apply Ideal.mem_span_singleton.mp
  rw [←reduction_kernel]
  exact RingHom.mem_ker.mpr h

private def scalar : K →+* Generic := base.comp C

/-- A nonzero generic coordinate has a primitive integral representative
up to a nonzero scalar in the seven-adic base field. -/
theorem normalize_generic_element {z : Generic} (zn : z ≠ 0) :
    ∃ (c : Kˣ) (a : Integral), reduction a ≠ 0 ∧
      z = base (C (c : K)) * algebraMap Integral Generic a := by
  obtain ⟨⟨b,t⟩,h⟩ := IsLocalization.surj (Submonoid.powers uniformizer) z
  have hb : b ≠ 0 := by
    intro E
    rw [E,map_zero] at h
    exact zn ((mul_eq_zero.mp h).resolve_right (IsLocalization.map_units Generic t).ne_zero)
  obtain ⟨n,a,ha,e⟩ := primitive_factor hb
  obtain ⟨m,hm⟩ := t.property
  change uniformizer^m = (t : Integral) at hm
  have hmap (k : ℕ) : scalar ((7 : K)^k) =
      algebraMap Integral Generic (uniformizer^k) := by
    simp only [map_pow,generic_uniformizer,scalar,RingHom.comp_apply]
  have H : z*scalar ((7 : K)^m) = scalar ((7 : K)^n)*algebraMap Integral Generic a := by
    rw [hmap m,hmap n,hm,←map_mul,←e]
    exact h
  have nonzero (k : ℕ) : (7 : K)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  let c := Units.mk0 ((7 : K)^n / (7 : K)^m) (div_ne_zero (nonzero n) (nonzero m))
  refine ⟨c,a,ha,?_⟩
  change z = scalar (c : K) * algebraMap Integral Generic a
  apply mul_right_cancel₀ ((isUnit_iff_ne_zero.mpr (nonzero m)).map scalar).ne_zero
  calc
    _ = _ := H
    _ = _ := by
      change scalar ((7 : K)^n)*algebraMap Integral Generic a =
        (scalar ((7 : K)^n/(7 : K)^m)*algebraMap Integral Generic a)*scalar ((7 : K)^m)
      rw [mul_right_comm,←map_mul,div_mul_cancel₀ _ (nonzero m)]

/-- Rescale a nonzero generic function by an integral power of seven so its
numerator and denominator both have a nonzero image in the special ring. -/
theorem normalize_function {f : FractionRing Integral} (fn : f ≠ 0) :
    ∃ (e : ℤ) (a b : Integral), reduction a ≠ 0 ∧ reduction b ≠ 0 ∧
      (algebraMap Integral (FractionRing Integral) uniformizer)^e * f =
        algebraMap Integral (FractionRing Integral) a / algebraMap Integral (FractionRing Integral) b := by
  obtain ⟨x,y,hy,eq⟩ := IsFractionRing.div_surjective Integral f
  let j := algebraMap Integral (FractionRing Integral)
  have yn : y ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hy
  have xn : x ≠ 0 := by
    intro z
    apply fn
    rw [←eq,z,map_zero,zero_div]
  obtain ⟨n,a,ha,ex⟩ := primitive_factor xn
  obtain ⟨m,b,hb,ey⟩ := primitive_factor yn
  have p0 : j uniformizer ≠ 0 := by
    simpa only [j,map_zero] using
      (IsFractionRing.injective Integral (FractionRing Integral)).ne uniformizer_ne_zero
  have bn : b ≠ 0 := fun h => hb (by simp [h])
  have b0 : j b ≠ 0 := by
    simpa only [j,map_zero] using (IsFractionRing.injective Integral (FractionRing Integral)).ne bn
  refine ⟨(m:ℤ)-(n:ℤ),a,b,ha,hb,?_⟩
  change (j uniformizer)^((m:ℤ)-(n:ℤ))*f = j a / j b
  rw [←eq,ex,ey,map_mul,map_mul,map_pow,map_pow,zpow_sub₀ p0,zpow_natCast,zpow_natCast]
  simp only [j] at p0 b0 ⊢
  field_simp [p0,b0]

/-- On this curve, a balanced principal relation specializes to a constant
at the generic point of the special fibre. -/
theorem constant_reduction_of_relation
    {I I' J J' : Ideal Integral} {a b u v : Integral}
    (NI : I*I' = Ideal.span {u}) (NJ : J*J' = Ideal.span {v})
    (hu : reduction u ≠ 0) (hv : reduction v ≠ 0)
    (ha : reduction a ≠ 0) (hb : reduction b ≠ 0)
    (balance : I.map reduction = J.map reduction)
    (generic : (Ideal.span {a}*I).map (algebraMap Integral Generic) =
      (Ideal.span {b}*J).map (algebraMap Integral Generic)) :
    ∃ c : ZMod 7, c ≠ 0 ∧
      algebraMap Special (FractionRing Special) (reduction a) /
          algebraMap Special (FractionRing Special) (reduction b) =
        algebraMap Special (FractionRing Special) (base (C c)) :=
  special_ratio_constant hb (associated_reduction_of_relation reduction uniformizer_ne_zero
    reduction_kernel NI NJ hu hv ha hb balance generic)

#print axioms constant_reduction_of_relation
#print axioms genericLocalization
#print axioms normalize_generic_element
#print axioms normalize_function

end
end MagicSquareCenter.MixedAbelSpecialization

