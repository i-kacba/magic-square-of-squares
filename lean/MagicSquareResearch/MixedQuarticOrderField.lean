import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! The quartic field for the mixed genus-two descent. -/
namespace MixedQuarticOrder

open Polynomial Matrix
open scoped NumberField

noncomputable section

def poly (R : Type*) [CommRing R] : R[X] :=
  X^4 - C 16 * X^3 + C 126 * X^2 + C 80 * X + C 1

def quartic {R : Type*} [CommRing R] (x : R) : R :=
  x^4-16*x^3+126*x^2+80*x+1

theorem poly_eval₂ {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : S) :
    (poly R).eval₂ f x = quartic x := by simp [poly,quartic,map_ofNat]

theorem poly_monic (R : Type*) [CommRing R] [Nontrivial R] : (poly R).Monic := by
  unfold poly
  monicity <;> decide

theorem poly_natDegree (R : Type*) [CommRing R] [Nontrivial R] : (poly R).natDegree=4 := by
  unfold poly
  compute_degree!

private def shifted : ℤ[X] := X^4+C (-12)*X^3+C 84*X^2+C 288*X+C 192

private theorem shifted_irreducible : Irreducible shifted := by
  let I : Ideal ℤ := Ideal.span {(3:ℤ)}
  have prime : I.IsPrime := (Ideal.span_singleton_prime (by decide : (3:ℤ)≠0)).mpr
    (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3))
  have monic : shifted.Monic := by unfold shifted; monicity <;> decide
  have deg : shifted.degree=(4 : WithBot ℕ) := by unfold shifted; compute_degree!
  apply irreducible_of_eisenstein_criterion prime
  · rw [monic.leadingCoeff]
    change (1:ℤ) ∉ Ideal.span {(3:ℤ)}
    rw [Ideal.mem_span_singleton]
    decide
  · intro j hj
    rw [deg] at hj
    have B : j<4 := by exact_mod_cast hj
    change shifted.coeff j ∈ Ideal.span {(3:ℤ)}
    rw [Ideal.mem_span_singleton]
    interval_cases j <;> norm_num [shifted,coeff_X_pow,coeff_C_mul,coeff_C,coeff_X]
  · rw [deg]
    decide
  · change shifted.coeff 0 ∉ (Ideal.span ({(3:ℤ)} : Set ℤ))^2
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    norm_num [shifted,coeff_X_pow,coeff_C_mul,coeff_C]
  · exact monic.isPrimitive

theorem poly_irreducible : Irreducible (poly ℚ) := by
  have monic : shifted.Monic := by unfold shifted; monicity <;> decide
  have H := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic.isPrimitive).mp shifted_irreducible
  let tr := algEquivAevalXAddC (1:ℚ)
  have E : shifted.map (Int.castRingHom ℚ) = tr (poly ℚ) := by
    change _ = (poly ℚ).comp (X+C 1)
    simp [shifted,poly,add_comp,sub_comp,mul_comp,pow_comp,map_ofNat]
    ring
  rw [E] at H
  exact (MulEquiv.irreducible_iff (f := tr.toMulEquiv)).mp H

instance : Fact (Irreducible (poly ℚ)) := ⟨poly_irreducible⟩

abbrev K := AdjoinRoot (poly ℚ)
abbrev O := 𝓞 K

def theta : K := AdjoinRoot.root (poly ℚ)

theorem theta_relation : quartic theta=0 := by
  rw [←poly_eval₂ (AdjoinRoot.of (poly ℚ)) theta]
  exact AdjoinRoot.eval₂_root (poly ℚ)

def power : PowerBasis ℚ K := AdjoinRoot.powerBasis poly_irreducible.ne_zero

instance : NumberField K where
  to_charZero := inferInstance
  to_finiteDimensional := power.finite

@[simp] theorem power_dim : power.dim=4 := poly_natDegree ℚ

theorem degree : Module.finrank ℚ K=4 := power.finrank.trans power_dim

def rationalBasis : Module.Basis (Fin 4) ℚ K := power.basis.reindex (finCongr power_dim)

theorem rationalBasis_apply (i : Fin 4) : rationalBasis i=theta^i.val := by
  rw [rationalBasis,Module.Basis.reindex_apply,power.basis_eq_pow]
  rfl

theorem theta_integral : IsIntegral ℤ theta := by
  refine ⟨poly ℤ,poly_monic ℤ,?_⟩
  rw [poly_eval₂]
  exact theta_relation

def thetaInt : O := ⟨theta,theta_integral⟩

@[simp] theorem coe_thetaInt : (thetaInt:K)=theta := rfl

def coords (u v w z : ℚ) : K :=
  u • (1:K) + v • theta + w • theta^2 + z • theta^3

theorem repr_coords (u v w z : ℚ) (i : Fin 4) :
    rationalBasis.repr (coords u v w z) i = ![u,v,w,z] i := by
  have H : coords u v w z = u • rationalBasis 0+v • rationalBasis 1+
      w • rationalBasis 2+z • rationalBasis 3 := by simp [coords,rationalBasis_apply]
  rw [H]
  fin_cases i <;> simp [Module.Basis.repr_self,Matrix.cons_val_two,Matrix.cons_val_three]

def companion : Matrix (Fin 4) (Fin 4) ℚ :=
  !![0,0,0,-1;1,0,0,-80;0,1,0,-126;0,0,1,16]

theorem leftMul_theta : Algebra.leftMulMatrix rationalBasis theta = companion := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul,rationalBasis_apply,←pow_succ']
  have T : theta^4 = coords (-1) (-80) (-126) 16 := by
    simp [coords,Algebra.smul_def]
    have H := theta_relation
    unfold quartic at H
    linear_combination H
  fin_cases j
  · change rationalBasis.repr (theta^1) i = companion i 0
    have R : theta^1=coords 0 1 0 0 := by simp [coords]
    rw [R,repr_coords]
    fin_cases i <;> rfl
  · change rationalBasis.repr (theta^2) i = companion i 1
    have R : theta^2=coords 0 0 1 0 := by simp [coords]
    rw [R,repr_coords]
    fin_cases i <;> rfl
  · change rationalBasis.repr (theta^3) i = companion i 2
    have R : theta^3=coords 0 0 0 1 := by simp [coords]
    rw [R,repr_coords]
    fin_cases i <;> rfl
  · change rationalBasis.repr (theta^4) i = companion i 3
    rw [T,repr_coords]
    fin_cases i <;> rfl

theorem leftMul_coords (u v w z : ℚ) :
    Algebra.leftMulMatrix rationalBasis (coords u v w z) =
      u • (1:Matrix (Fin 4) (Fin 4) ℚ)+v • companion+w • companion^2+z • companion^3 := by
  simp only [coords,map_add,map_smul,map_one,map_pow,leftMul_theta]

#print axioms poly_irreducible
#print axioms leftMul_coords
end
end MixedQuarticOrder
