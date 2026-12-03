import MagicSquareResearch.Edge01AbelSpecialFiber
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! Primitive representatives for the 43-adic normalization. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre

open Polynomial Edge01SquareDisk
open scoped nonZeroDivisors
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]
abbrev inc : O →+* K := PadicInt.Coe.ringHom

private theorem scale_coefficient (x : K) :
    ∃ (n : ℕ) (u : O), x*(43:K)^n=inc u := by
  obtain ⟨a,b,hb,hx⟩ := IsFractionRing.div_surjective O x
  have bn : b≠0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  obtain ⟨n,u,eq⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible bn
    (by simpa using (PadicInt.irreducible_p (p:=43)))
  have Eb : inc b=inc (u:O)*(43:K)^n := by simpa [map_mul,map_pow,map_ofNat] using congrArg inc eq
  have bn' : inc b≠0 := PadicInt.coe_ne_zero.mpr bn
  refine ⟨n,a*(↑u⁻¹:O),?_⟩
  apply mul_right_cancel₀ bn'
  rw [←hx]
  change ((inc a/inc b)*(43:K)^n)*inc b=inc (a*(↑u⁻¹:O))*inc b
  rw [mul_right_comm (inc a/inc b),div_mul_cancel₀ _ bn',map_mul,Eb]
  rw [mul_assoc,←mul_assoc (inc (↑u⁻¹:O)),←map_mul,Units.inv_mul,map_one,one_mul]

private theorem map_denom (n : ℕ) : (C ((43:O)^n):O[X]).map inc=C ((43:K)^n) := by
  rw [map_C,map_pow,map_ofNat]

private theorem scale_polynomial (f : K[X]) :
    ∃ (n : ℕ) (g : O[X]), f*C ((43:K)^n)=g.map inc := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨n,a,ha⟩ := hp
    obtain ⟨m,b,hb⟩ := hq
    refine ⟨n+m,a*C ((43:O)^m)+b*C ((43:O)^n),?_⟩
    simp only [Polynomial.map_add,Polynomial.map_mul,map_denom,←ha,←hb,pow_add,map_mul]
    ring
  | monomial i x =>
    obtain ⟨n,a,ha⟩ := scale_coefficient x
    exact ⟨n,monomial i a,by rw [monomial_mul_C,map_monomial,ha]⟩

instance : Algebra Integral Generic := (coefficientMap inc).toAlgebra

theorem generic_prime : algebraMap Integral Generic prime=base (C (43:K)) := by
  change coefficientMap inc (base (C (43:O)))=_
  rw [map_base,map_C,map_ofNat]

instance : IsLocalization (Submonoid.powers prime) Generic where
  map_units s := by
    obtain ⟨n,e⟩ := s.property
    change IsUnit (algebraMap Integral Generic (s:Integral))
    rw [←e,map_pow,generic_prime]
    exact (((isUnit_iff_ne_zero.mpr (by norm_num : (43:K)≠0)).map C).map base).pow n
  surj z := by
    obtain ⟨n,a,ha⟩ := scale_polynomial z.re
    obtain ⟨m,b,hb⟩ := scale_polynomial z.im
    refine ⟨(⟨a*C ((43:O)^m),b*C ((43:O)^n)⟩,⟨prime^(n+m),⟨n+m,rfl⟩⟩),?_⟩
    change z*algebraMap Integral Generic (prime^(n+m)) =
      coefficientMap inc ⟨a*C ((43:O)^m),b*C ((43:O)^n)⟩
    rw [map_pow,generic_prime,←map_pow (base:K[X] →+* Generic),←map_pow C]
    apply QuadraticAlgebra.ext
    · simp only [QuadraticAlgebra.re_mul,base_re,base_im,mul_zero,add_zero,map_re]
      change z.re*C ((43:K)^(n+m))=(a*C ((43:O)^m)).map inc
      rw [Polynomial.map_mul,map_denom,←ha,pow_add,map_mul,mul_assoc]
    · simp only [QuadraticAlgebra.im_mul,base_re,base_im,mul_zero,zero_mul,zero_add,add_zero,map_im]
      change z.im*C ((43:K)^(n+m))=(b*C ((43:O)^n)).map inc
      rw [Polynomial.map_mul,map_denom,←hb,pow_add,map_mul]
      ring
  exists_of_eq {x y} h := by
    have e : x=y := coefficientMap_injective (f:=inc) (fun _ _ h => Subtype.ext h) h
    exact ⟨1,by simp [e]⟩

private theorem prime_nonunit : ¬IsUnit prime := by
  intro h
  have E : reduction prime=0 := RingHom.mem_ker.mp
    (reduction_kernel.symm ▸ Ideal.subset_span (Set.mem_singleton prime))
  exact (h.map reduction).ne_zero E

private theorem primitive_factor {x : Integral} (hx : x≠0) :
    ∃ (n : ℕ) (a : Integral), reduction a≠0 ∧ x=prime^n*a := by
  let : IsNoetherianRing Integral := IsNoetherianRing.of_finite O[X] Integral
  let : WfDvdMonoid Integral := IsNoetherianRing.wfDvdMonoid
  obtain ⟨n,a,H,e⟩ := WfDvdMonoid.max_power_factor' hx prime_nonunit
  refine ⟨n,a,fun h => H ?_,e⟩
  apply Ideal.mem_span_singleton.mp
  rw [←reduction_kernel]
  exact RingHom.mem_ker.mpr h

def scalar : K →+* Generic := base.comp C

theorem normalize_element {z : Generic} (zn : z≠0) :
    ∃ (c : Kˣ) (a : Integral), reduction a≠0 ∧
      z=scalar (c:K)*algebraMap Integral Generic a := by
  obtain ⟨⟨b,t⟩,h⟩ := IsLocalization.surj (Submonoid.powers prime) z
  have hb : b≠0 := by
    intro E
    rw [E,map_zero] at h
    exact zn ((mul_eq_zero.mp h).resolve_right (IsLocalization.map_units Generic t).ne_zero)
  obtain ⟨n,a,ha,e⟩ := primitive_factor hb
  obtain ⟨m,hm⟩ := t.property
  change prime^m=(t:Integral) at hm
  have hmap (i : ℕ) : scalar ((43:K)^i)=algebraMap Integral Generic (prime^i) := by
    simp only [map_pow,generic_prime,scalar,RingHom.comp_apply]
  have H : z*scalar ((43:K)^m)=scalar ((43:K)^n)*algebraMap Integral Generic a := by
    rw [hmap m,hmap n,hm,←map_mul,←e]
    exact h
  have nonzero (i : ℕ) : (43:K)^i≠0 := pow_ne_zero _ (by norm_num)
  let c := Units.mk0 ((43:K)^n/(43:K)^m) (div_ne_zero (nonzero n) (nonzero m))
  refine ⟨c,a,ha,?_⟩
  apply mul_right_cancel₀ ((isUnit_iff_ne_zero.mpr (nonzero m)).map scalar).ne_zero
  rw [H]
  change scalar ((43:K)^n)*algebraMap Integral Generic a =
    (scalar ((43:K)^n/(43:K)^m)*algebraMap Integral Generic a)*scalar ((43:K)^m)
  rw [mul_right_comm,←map_mul,div_mul_cancel₀ _ (nonzero m)]

#print axioms normalize_element

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel.Fibre
