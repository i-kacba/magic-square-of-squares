import MagicSquareResearch.MixedAbelSpecializationRelation
import Mathlib.RingTheory.Localization.Away.Basic

/-! Clearing the actual principal relation with poles only above its
four specified abscissa factors. -/
namespace MagicSquareCenter.MixedAbelTraceSupport

open Polynomial MixedCantorLog MixedCantorGeometry MixedAbelRelation
open MixedAbelSpecialization (rationalLeft rationalRight rationalCenterIdeal clear_rational_relation)
noncomputable section

/-- The extra factor X allows the zero-disk center in either disk. -/
def supportPolynomial (x : ℚ) : ℚ[X] :=
  eleven.u * seed.u * (X-C x) * X

theorem support_monic (x : ℚ) : (supportPolynomial x).Monic :=
  ((eleven_valid.1.mul seed_valid.1).mul (monic_X_sub_C x)).mul monic_X

private theorem base_u_mem (A : Chart) : base A.u ∈ mumford A :=
  Ideal.subset_span (by simp)

theorem base_mem_mumford_of_dvd {A : Chart} {p : ℚ[X]} (D : A.u ∣ p) :
    base p ∈ mumford A := by
  obtain ⟨q,rfl⟩ := D
  rw [map_mul,mul_comm]
  exact (mumford A).mul_mem_left _ (base_u_mem A)

theorem support_abscissae (x y : ℚ) :
    eleven.u ∣ supportPolynomial x ∧ seed.u ∣ supportPolynomial x ∧
      (pointChart x y).u ∣ supportPolynomial x ∧ branch.u ∣ supportPolynomial x := by
  refine ⟨⟨seed.u*(X-C x)*X,?_⟩,⟨eleven.u*(X-C x)*X,?_⟩,
    ⟨eleven.u*seed.u*X,?_⟩,⟨eleven.u*seed.u*(X-C x),?_⟩⟩ <;>
    simp only [supportPolynomial,pointChart,branch] <;> ring

/-- The ordinary Mumford ideal becomes the unit ideal after inverting
a multiple of its abscissa polynomial. -/
theorem mumford_map_away_eq_top {A : Chart} {p : ℚ[X]} (D : A.u ∣ p) :
    (mumford A).map (algebraMap Affine (Localization.Away (base p))) = ⊤ := by
  let S := Localization.Away (base p)
  let j := algebraMap Affine S
  have P : IsUnit (j (base p)) := IsLocalization.Away.algebraMap_isUnit (S := S) (base p)
  have M := Ideal.mem_map_of_mem j (base_mem_mumford_of_dvd D)
  exact Ideal.eq_top_of_isUnit_mem _ M P

theorem support_power_mem_left (x y : ℚ) (atZero : Bool) (m n : ℤ) :
    (base (supportPolynomial x))^(n.toNat+(-n).toNat+(m.toNat+(-m).toNat)) ∈
      rationalLeft x y atZero m n := by
  obtain ⟨E,S,P,B⟩ := support_abscissae x y
  have Z : base (supportPolynomial x)∈rationalCenterIdeal atZero := by
    cases atZero
    · simp [rationalCenterIdeal]
    · simpa only [rationalCenterIdeal,if_true] using base_mem_mumford_of_dvd B
  rw [pow_add,pow_add _ n.toNat,pow_add _ m.toNat,rationalLeft]
  exact Ideal.mul_mem_mul
    (Ideal.mul_mem_mul (Ideal.pow_mem_pow (base_mem_mumford_of_dvd E) _)
      (Ideal.pow_mem_pow (base_mem_mumford_of_dvd S) _))
    (Ideal.mul_mem_mul (Ideal.pow_mem_pow Z _)
      (Ideal.pow_mem_pow (base_mem_mumford_of_dvd P) _))

/-- Multiplication by any element of the cleared left ideal makes the
actual principal function integral on the affine chart. -/
theorem function_mul_left_mem {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h atZero)^m)
    {t : Affine} (ht : t∈rationalLeft x y atZero m n) :
    ∃ z ∈ rationalRight x y atZero m n,
      (f : FractionRing Affine) * algebraMap Affine (FractionRing Affine) t =
        algebraMap Affine (FractionRing Affine) z := by
  obtain ⟨a,b,bn,F,I⟩ := clear_rational_relation h atZero m n f rel
  have ha : a∈Ideal.span ({a} : Set Affine) := Ideal.subset_span (by simp)
  have H := Ideal.mul_mem_mul ha ht
  rw [I] at H
  obtain ⟨z,hz,H⟩ := Ideal.mem_span_singleton_mul.mp H
  refine ⟨z,hz,?_⟩
  let j := algebraMap Affine (FractionRing Affine)
  have J : j b ≠ 0 := by
    simpa only [map_zero] using (IsFractionRing.injective Affine (FractionRing Affine)).ne bn
  rw [F,div_mul_eq_mul_div,div_eq_iff J]
  have eq := congrArg j H
  simp only [map_mul] at eq
  simpa only [mul_comm (j b)] using eq.symm

private theorem fraction_ne {z : Affine} (h : z ≠ 0) :
    algebraMap Affine (FractionRing Affine) z ≠ 0 := by
  simpa only [map_zero] using (IsFractionRing.injective Affine (FractionRing Affine)).ne h

/-- A representative of the actual function with denominator a power of
the product of the four abscissa polynomials. -/
theorem principal_function_power_denominator {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h atZero)^m) :
    ∃ z : Affine, (f : FractionRing Affine) =
      algebraMap Affine (FractionRing Affine) z /
        algebraMap Affine (FractionRing Affine) (base ((supportPolynomial x)^
          (n.toNat+(-n).toNat+(m.toNat+(-m).toNat)))) := by
  obtain ⟨z,_,E⟩ := function_mul_left_mem h atZero m n f rel (support_power_mem_left x y atZero m n)
  refine ⟨z,(eq_div_iff ?_).mpr (by simpa only [map_pow] using E)⟩
  exact fraction_ne (base_ne_zero (pow_ne_zero _ (support_monic x).ne_zero))

def awayToFunction (p : ℚ[X]) (hp : p ≠ 0) :
    Localization.Away (base p) →+* FractionRing Affine :=
  IsLocalization.Away.lift (base p) (isUnit_iff_ne_zero.mpr
    (fraction_ne (base_ne_zero hp)))

theorem principal_function_mem_away {x y : ℚ} (h : y^2=x*MixedPairHalf.D x)
    (atZero : Bool) (m n : ℤ) (f : (FractionRing Affine)ˣ)
    (rel : anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h atZero)^m) :
    (f : FractionRing Affine) ∈ (awayToFunction (supportPolynomial x) (support_monic x).ne_zero).range := by
  obtain ⟨z,E⟩ := principal_function_power_denominator h atZero m n f rel
  let k := n.toNat+(-n).toNat+(m.toNat+(-m).toNat)
  let D := base (supportPolynomial x)
  let S := Localization.Away D
  let j := algebraMap Affine (FractionRing Affine)
  let v : Submonoid.powers D := ⟨D^k,⟨k,rfl⟩⟩
  refine ⟨IsLocalization.mk' S z v,?_⟩
  have hn : j (v : Affine)≠0 := by
    change j (D^k)≠0
    rw [map_pow]
    exact pow_ne_zero _ (fraction_ne (base_ne_zero (support_monic x).ne_zero))
  calc
    _ = j z / j (v : Affine) := by
      apply (eq_div_iff hn).mpr
      have F (a : Affine) : awayToFunction (supportPolynomial x) (support_monic x).ne_zero
          (algebraMap Affine S a)=j a := IsLocalization.Away.lift_eq _ _ _
      rw [←F (v : Affine),←map_mul,IsLocalization.mk'_spec,F]
    _ = _ := by simpa only [v,D,map_pow] using E.symm

#print axioms mumford_map_away_eq_top
#print axioms function_mul_left_mem
#print axioms principal_function_power_denominator
#print axioms principal_function_mem_away

end
end MagicSquareCenter.MixedAbelTraceSupport

