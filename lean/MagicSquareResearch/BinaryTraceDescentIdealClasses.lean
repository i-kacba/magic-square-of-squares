import MagicSquareResearch.BinaryTraceDescentFive
import MagicSquareResearch.BinaryTraceDescentIdealSquares
import MagicSquareResearch.BinaryTraceDescentClass17
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! Ideal exponent parity and its translation to the class 17 premises. -/
namespace BinaryTraceDescent.CubicField

open Ideal NumberField UniqueFactorizationMonoid
open scoped NumberField BigOperators Classical

noncomputable section

local instance : IsPrincipalIdealRing O := pid

private abbrev L : Ideal O := Ideal.span {linearPrime}
private abbrev Q5 : Ideal O := Ideal.span {quadraticPrime}

private theorem count_even_at_linear {I : Ideal O} (I0 : I ≠ ⊥)
    (hN : IsSquare (absNorm I)) (mem : L ∈ supp I) :
    Even (exponent I L) := by
  have eq := norm_factorization I0 5
  let f := fun P : Ideal O => exponent I P * (absNorm P).factorization 5
  have evenTerms (P : Ideal O) (hP : P ∈ (supp I).erase L) : Even (f P) := by
    have H := Finset.mem_erase.mp hP
    letI : P.IsPrime := Ideal.isPrime_of_prime (factor_prime H.2)
    letI : NeZero P := ⟨(factor_prime H.2).ne_zero⟩
    by_cases same : rationalPrime P=5
    · have hp : P=Q5 := (primes_over_five P same).resolve_left H.1
      subst P
      have W : (25:ℕ).factorization 5 = 2 := Nat.factorization_pow_self (p:=5) (n:=2) (by decide)
      change Even (exponent I Q5 * (absNorm Q5).factorization 5)
      rw [quadratic_norm,W]
      exact ⟨exponent I Q5,by omega⟩
    · change Even (exponent I P * (absNorm P).factorization 5)
      rw [factorization_zero_of_other_prime P (by decide : Nat.Prime 5) (Ne.symm same),mul_zero]
      exact ⟨0,rfl⟩
  have rest : Even ((supp I).erase L |>.sum f) :=
    Finset.even_sum f evenTerms
  have sumEq := Finset.sum_erase_add (s:=supp I) f mem
  change (absNorm I).factorization 5 = (supp I).sum f at eq
  have oneTerm : f L = exponent I L := by
    dsimp [f]
    rw [linear_norm, Nat.Prime.factorization_self (by decide : Nat.Prime 5),mul_one]
  have totalEven : Even ((supp I).sum f) := by
    obtain ⟨x,Hx⟩ := (isSquare_iff_exists_sq _).mp hN
    rw [← eq,Hx,Nat.factorization_pow,Finsupp.smul_apply]
    exact ⟨x.factorization 5,by simp [nsmul_eq_mul,two_mul]⟩
  rw [← sumEq,oneTerm] at totalEven
  exact (Nat.even_add.mp totalEven).mp rest

private theorem exponent_quadratic_le_one {A B : ℤ} (cop : IsCoprime A B) :
    let I := Ideal.span {numerator (-5) A B}
    I ≠ ⊥ → exponent I Q5 ≤ 1 := by
  intro I I0
  have no2 : ¬quadraticPrime^2 ∣ numerator (-5) A B := by
    by_cases h : (5:ℤ)∣A
    · exact (quadratic_exact_once cop h).2
    · exact fun H => quadratic_not_dvd_of_not_five h ((dvd_pow_self _ (by decide : 2≠0)).trans H)
  have p : Prime Q5 := Ideal.prime_of_isPrime (by simp [prime_quadratic.ne_zero])
    ((Ideal.span_singleton_prime prime_quadratic.ne_zero).mpr prime_quadratic)
  by_contra! h
  have D : Q5^2 ∣ I := by
    apply (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ p.ne_zero) I0).2
    rw [p.irreducible.normalizedFactors_pow,normalize_eq]
    exact Multiset.le_count_iff_replicate_le.mp (show 2 ≤ exponent I Q5 by omega)
  apply no2
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_pow,
    Ideal.span_singleton_le_iff_mem,Ideal.mem_span_singleton] at D
  exact D

theorem minus_five_classes : MinusFiveClassList := by
  intro A B C cop BB HC
  let I := Ideal.span {numerator (-5) A B}
  have nz := numerator_ne_zero (d:= -5) (A:=A) (by decide) BB.ne'
  have I0 : I ≠ ⊥ := by simp [I,nz]
  have N : Algebra.norm ℤ (numerator (-5) A B) = C^2 := (numerator_norm (-5) A B).trans HC.symm
  have SN : IsSquare (absNorm I) := by
    change IsSquare (absNorm (Ideal.span {numerator (-5) A B}))
    rw [Ideal.absNorm_span_singleton,N,Int.natAbs_pow]
    exact (isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩
  let e := exponent I Q5
  have e1 : e ≤ 1 := exponent_quadratic_le_one cop I0
  have eEven (P : Ideal O) (H : P ∈ supp I) (ne : P ≠ Q5) : Even (exponent I P) := by
    letI : P.IsPrime := Ideal.isPrime_of_prime (factor_prime H)
    letI : NeZero P := ⟨(factor_prime H).ne_zero⟩
    have pp := rationalPrime_prime P
    by_cases p5 : rationalPrime P=5
    · have isL := (primes_over_five P p5).resolve_right ne
      subst P
      exact count_even_at_linear I0 SN H
    · apply count_even_away cop I0 H SN
      intro hd
      exact p5 ((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 5)).mp
        (by simpa using Int.natAbs_dvd_natAbs.mpr hd))
  obtain ⟨u,z,Un,Z⟩ := unit_and_square_of_ideal (q:=quadraticPrime) (by rw [pi_norm]; decide) N nz
    (reconstruct_sq (Q:=Q5) I0 rfl e1 eEven)
  have cases : exponent I Q5=0 ∨ exponent I Q5=1 := by omega
  rcases cases with E|E
  · rw [E,pow_zero,mul_one] at Z
    rcases norm_one_unit_classes u Un with ⟨v,V⟩ | ⟨v,V⟩
    · exact Or.inl ((inClass_iff (-5) A B .plain).2 ⟨v*z,by rw [Z,V,classRep_plain]; ring⟩)
    · exact Or.inr (Or.inl ((inClass_iff (-5) A B .theta).2 ⟨v*z,by rw [Z,V]; ring⟩))
  · rw [E,pow_one] at Z
    rcases norm_one_unit_classes u Un with ⟨v,V⟩ | ⟨v,V⟩
    · exact Or.inr (Or.inr (Or.inl ((inClass_iff (-5) A B .pi).2 ⟨v*z,by rw [Z,V]; ring⟩)))
    · exact Or.inr (Or.inr (Or.inr ((inClass_iff (-5) A B .thetaPi).2
        ⟨v*z,by rw [Z,V,classRep_thetaPi]; ring⟩)))

theorem one_affine_points (x y : ℚ) :
    y^2 = x^3+(x+1)^2 ↔ x=0 ∧ (y=1 ∨ y= -1) :=
  rational_one_points_of_classes one_classes x y

theorem minus_five_no_affine_point (x y : ℚ) :
    ¬ y^2 = x^3-5*(x-5)^2 :=
  rational_minus_five_of_classes minus_five_classes

#print axioms minus_five_classes
#print axioms one_affine_points
#print axioms minus_five_no_affine_point
end
end BinaryTraceDescent.CubicField

namespace ThreePrimeResidual.Physical.Binary.Last.Composite
open MagicSquareCenter

theorem excluded_by_cubic_descent
    {A : Fin 3 → G} (B : Blocks A) {m x y : ℤ}
    (distinct : (grid m x y).Injective2) (fit : Fits (namedWord 17 A) x y) : False :=
  excluded_of_ideal_classes BinaryTraceDescent.CubicField.one_classes
    BinaryTraceDescent.CubicField.minus_five_classes B distinct fit

#print axioms excluded_by_cubic_descent
end ThreePrimeResidual.Physical.Binary.Last.Composite

