import MagicSquareResearch.BinaryTraceDescentIntegers
import Mathlib.RingTheory.Ideal.Int

/-! Prime ideals containing a primitive numerator away from the twist parameter. -/
namespace BinaryTraceDescent.CubicField

open Ideal NumberField
open scoped NumberField

noncomputable section

def rationalPrime (P : Ideal O) : ℕ := absNorm (under ℤ P)

theorem rationalPrime_prime (P : Ideal O) [P.IsPrime] [NeZero P] :
    (rationalPrime P).Prime := Nat.absNorm_under_prime P

theorem cast_mem_prime_iff (P : Ideal O) (a : ℤ) :
    (a:O) ∈ P ↔ (rationalPrime P:ℤ) ∣ a := Int.cast_mem_ideal_iff

theorem quotient_cast_zero (P : Ideal O) :
    (rationalPrime P : O ⧸ P) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk P), Ideal.Quotient.eq_zero_iff_mem]
  exact Int.absNorm_under_mem P

def residueCast (P : Ideal O) : ZMod (rationalPrime P) →+* O ⧸ P := by
  letI : CharP (O ⧸ P) (rationalPrime P) := by
    rw [← show ringChar (O ⧸ P) = rationalPrime P from Ideal.ringChar_quot P]
    exact ringChar.charP _
  exact ZMod.castHom (dvd_refl _) (O ⧸ P)

private theorem quotient_evaluation (P : Ideal O) {a : ℤ}
    (h : Ideal.Quotient.mk P root = a) (u v w : ℤ) :
    Ideal.Quotient.mk P (interpret root ((u:O),(v:O),(w:O))) =
      ((u+v*a+w*a^2:ℤ):O ⧸ P) := by
  simp [interpret,h]

theorem norm_of_integral_residue (P : Ideal O) [P.IsPrime] [NeZero P] {a : ℤ}
    (h : Ideal.Quotient.mk P root = a) : absNorm P = rationalPrime P := by
  letI : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance (NeZero.ne _)
  letI : Fact (rationalPrime P).Prime := ⟨rationalPrime_prime P⟩
  let f := residueCast P
  have surj : Function.Surjective f := by
    intro x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨u,v,w⟩,rfl⟩ := integral_coordinates z
    refine ⟨((u+v*a+w*a^2:ℤ):ZMod (rationalPrime P)),?_⟩
    rw [map_intCast,quotient_evaluation P h]
  let e := RingEquiv.ofBijective f ⟨f.injective,surj⟩
  simpa [Ideal.absNorm_apply,Submodule.cardQuot_apply] using (Nat.card_congr e.toEquiv).symm

theorem eq_of_integral_residue {P Q : Ideal O} (h : rationalPrime P = rationalPrime Q)
    {a : ℤ} (p : Ideal.Quotient.mk P root = a) (q : Ideal.Quotient.mk Q root = a) :
    P = Q := by
  ext z
  obtain ⟨⟨u,v,w⟩,rfl⟩ := integral_coordinates z
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem,
    quotient_evaluation P p, quotient_evaluation Q q]
  rw [← map_intCast (Ideal.Quotient.mk P), ← map_intCast (Ideal.Quotient.mk Q)]
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem,
    cast_mem_prime_iff,cast_mem_prime_iff,h]

theorem root_of_linear_relation (P : Ideal O) {A D r s : ℤ}
    (eq : r*D+s*(rationalPrime P:ℤ)=1) (h : (A:O)-(D:O)*root ∈ P) :
    Ideal.Quotient.mk P root = ((r*A:ℤ):O ⧸ P) := by
  have E := (Ideal.Quotient.eq_zero_iff_mem.mpr h :
    Ideal.Quotient.mk P ((A:O)-(D:O)*root) = 0)
  have H := congrArg (Int.castRingHom (O ⧸ P)) eq
  change ((r*D+s*(rationalPrime P:ℤ):ℤ):O ⧸ P) = (1:O ⧸ P) at H
  push_cast at H
  simp only [quotient_cast_zero,mul_zero,add_zero] at H
  simp only [map_sub,map_mul,map_intCast] at E
  push_cast
  linear_combination -(r:O ⧸ P)*E - Ideal.Quotient.mk P root*H

private theorem complementary_coprime (P : Ideal O) [P.IsPrime] [NeZero P]
    {d A B : ℤ} (h : numerator d A B ∈ P) (cop : IsCoprime A B)
    (hd : ¬ (rationalPrime P:ℤ) ∣ d) :
    IsCoprime (d*B^2) (rationalPrime P:ℤ) := by
  let p := (rationalPrime P:ℤ)
  have pp : Prime p := Nat.prime_iff_prime_int.mp (rationalPrime_prime P)
  have nb : ¬p ∣ B := by
    intro H
    have Bp := (cast_mem_prime_iff P B).mpr H
    have addp : (d:O)*(B:O)^2*root ∈ P := by
      exact P.mul_mem_right root (P.mul_mem_left (d:O) (by
        rw [pow_two]
        exact P.mul_mem_left (B:O) Bp))
    have L : (A:O) ∈ P := by
      have hh := P.add_mem h addp
      simpa [numerator] using hh
    have unit : IsUnit p :=
      (cop.of_isCoprime_of_dvd_left ((cast_mem_prime_iff P A).mp L)).isUnit_of_dvd H
    exact pp.not_isUnit unit
  exact ((pp.coprime_iff_not_dvd.mpr hd).symm.mul_left
    ((pp.coprime_iff_not_dvd.mpr nb).symm.pow_left (m:=2)))

theorem norm_and_uniqueness_away_from_twist (P : Ideal O) [P.IsPrime] [NeZero P]
    {d A B : ℤ} (cop : IsCoprime A B) (h : numerator d A B ∈ P)
    (hd : ¬ (rationalPrime P:ℤ) ∣ d) :
    absNorm P = rationalPrime P ∧
      ∀ Q : Ideal O, rationalPrime Q = rationalPrime P → numerator d A B ∈ Q → Q=P := by
  obtain ⟨r,s,e⟩ := complementary_coprime P h cop hd
  have cast_linear (Q : Ideal O) (same : rationalPrime Q = rationalPrime P)
      (hq : numerator d A B ∈ Q) : Ideal.Quotient.mk Q root = (r*A:ℤ) := by
    apply root_of_linear_relation Q (D:=d*B^2) (s:=s)
    · simpa only [same] using e
    · simpa [numerator] using hq
  have Hp := cast_linear P rfl h
  exact ⟨norm_of_integral_residue P Hp, fun Q H hq =>
    eq_of_integral_residue H (cast_linear Q H hq) Hp⟩

#print axioms norm_and_uniqueness_away_from_twist
end
end BinaryTraceDescent.CubicField

