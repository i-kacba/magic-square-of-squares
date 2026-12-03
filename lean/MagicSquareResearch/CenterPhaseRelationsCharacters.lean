import MagicSquareResearch.CenterPhaseRelationsValuations

/-! A unit-circle character of finite order has zero Gaussian exponents. -/
namespace MagicSquareCenter.PhaseRelations

open ThreePrimeResidual GlobalQuartet

private theorem phaseExponent_mul {g u v : G} (P : Prime g) (U : u≠0) (V : v≠0) :
    phaseExponent g (u*v)=phaseExponent g u+phaseExponent g v := by
  have U' : star u≠0 := by simpa using U
  have V' : star v≠0 := by simpa using V
  rw [phaseExponent,star_mul,
    multiplicity_mul P (FiniteMultiplicity.of_prime_left P (mul_ne_zero U V)),
    multiplicity_mul P (FiniteMultiplicity.of_prime_left P (mul_ne_zero V' U'))]
  unfold phaseExponent
  push_cast
  ring

private theorem phaseExponent_pow {g u : G} (P : Prime g) (U : u≠0) (k : ℕ) :
    phaseExponent g (u^k)=(k:ℤ)*phaseExponent g u := by
  have U' : star u≠0 := by simpa using U
  rw [phaseExponent,star_pow,(FiniteMultiplicity.of_prime_left P U).multiplicity_pow P,
    (FiniteMultiplicity.of_prime_left P U').multiplicity_pow P]
  unfold phaseExponent
  push_cast
  ring

private theorem phaseExponent_star (g u : G) : phaseExponent g (star u)= -phaseExponent g u := by
  simp only [phaseExponent,star_star,neg_sub]

private theorem phaseExponent_prod {ι : Type*} {g : G} (P : Prime g)
    (s : Finset ι) (w : ι → G) (nz : ∀ i, w i≠0) :
    phaseExponent g (∏ i ∈ s, w i)=∑ i ∈ s, phaseExponent g (w i) := by
  have nstar (i : ι) : star (w i)≠0 := by simpa using nz i
  simp only [phaseExponent,star_prod,multiplicity_product P s w nz,
    multiplicity_product P s (fun i => star (w i)) nstar]
  push_cast
  rw [Finset.sum_sub_distrib]

private def signedWord (z : G) (n : ℤ) := z^n.toNat*(star z)^(-n).toNat

private theorem signedWord_ne_zero {z : G} (h : z≠0) (n : ℤ) : signedWord z n≠0 :=
  mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ (by simpa using h))

private theorem signedWord_phase (u : G) (n : ℤ) :
    gaussPhase (signedWord u n)=gaussPhase u^n := by
  cases n <;> simp [signedWord,gaussPhase_pow,gaussPhase_star,inv_pow,zpow_negSucc]

private theorem signedWord_exponent {g z : G} (P : Prime g) (Z : z≠0) (n : ℤ) :
    phaseExponent g (signedWord z n)=n*phaseExponent g z := by
  have Z' : star z≠0 := by simpa using Z
  rw [signedWord,phaseExponent_mul P (pow_ne_zero _ Z) (pow_ne_zero _ Z'),
    phaseExponent_pow P Z,phaseExponent_pow P Z',phaseExponent_star]
  have H : (n.toNat:ℤ)-((-n).toNat:ℤ)=n := by omega
  linear_combination phaseExponent g z * H

private theorem fourth_phase_exponent {g u : G} (P : Prime g) (U : u≠0)
    (h : gaussPhase u^4=1) : phaseExponent g u=0 := by
  have bar : star u≠0 := by simpa using U
  have hbar : (((star u)^4:G):ℂ)≠0 :=
    GaussianInt.toComplex_eq_zero.not.mpr (pow_ne_zero _ bar)
  have fractional : (((u^4:G):ℂ))/(((star u)^4:G):ℂ)=1 := by
    change GaussianInt.toComplex (u^4)/GaussianInt.toComplex ((star u)^4)=1
    rw [map_pow,map_pow]
    simpa only [gaussPhase,div_pow] using h
  have both : u^4=(star u)^4 := GaussianInt.toComplex_injective
    (by simpa only [one_mul] using (div_eq_iff hbar).mp fractional)
  have E := congrArg (multiplicity g) both
  rw [(FiniteMultiplicity.of_prime_left P U).multiplicity_pow P,
    (FiniteMultiplicity.of_prime_left P bar).multiplicity_pow P] at E
  unfold phaseExponent
  omega

/-- The integer character can have either sign in every coordinate.
A product in the fourth roots of unity has zero total exponent at
every Gaussian prime. -/
theorem character_exponent_zero {ι : Type*} [Fintype ι] {g : G} (P : Prime g)
    (w : ι → G) (nz : ∀ i, w i≠0) (n : ι → ℤ)
    (torsion : (∏ i, gaussPhase (w i)^(n i))^4=1) :
    ∑ i, n i*phaseExponent g (w i)=0 := by
  let V (i : ι) := signedWord (w i) (n i)
  have Vnz (i : ι) := signedWord_ne_zero (nz i) (n i)
  have prod : gaussPhase (∏ i, V i)=∏ i, gaussPhase (w i)^(n i) := by
    rw [gaussPhase_prod]
    exact Finset.prod_congr rfl (fun i _ => signedWord_phase _ _)
  have H := fourth_phase_exponent P (Finset.prod_ne_zero_iff.mpr (fun i _ => Vnz i))
    (by rw [prod]; exact torsion)
  rw [phaseExponent_prod P Finset.univ V Vnz] at H
  simpa only [V,fun i => signedWord_exponent P (nz i) (n i)] using H

/-- Gaussian units in the column factorization only change the phases by
a fourth root of unity and leave the torsion-character test unchanged. -/
theorem unit_character_fourth {ι : Type*} [Fintype ι] (u w : ι → G)
    (units : ∀ i, (u i).norm.natAbs=1) (n : ι → ℤ) :
    (∏ i, gaussPhase (u i*w i)^(n i))^4=(∏ i, gaussPhase (w i)^(n i))^4 := by
  rw [←Finset.prod_pow,←Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  have sg := unit_phase_sign (units i)
  have F : gaussPhase (u i)^4=1 := by rcases sg with h|h <;> norm_num [h]
  have E : (gaussPhase (u i)^(n i))^4=1 := by
    calc (gaussPhase (u i)^(n i))^4 = (gaussPhase (u i)^4)^(n i) := by
           simp only [←zpow_natCast,←zpow_mul]; rw [mul_comm (n i)]
         _ = 1 := by simp [F]
  rw [gaussPhase_mul,mul_zpow,mul_pow,E,one_mul]

#print axioms character_exponent_zero
#print axioms unit_character_fourth
end MagicSquareCenter.PhaseRelations
