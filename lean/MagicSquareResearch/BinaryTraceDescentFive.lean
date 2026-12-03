import MagicSquareResearch.BinaryTraceDescentUnits
import MagicSquareResearch.BinaryTraceDescentResidue

/-! The two primes above five and the exceptional exponent on the twist. -/
namespace BinaryTraceDescent.CubicField

open Ideal NumberField
open scoped NumberField

noncomputable section

local instance : IsPrincipalIdealRing O := pid

def linearPrime : O := 1-root

abbrev quadraticPrime : O := classRep .pi

theorem linear_norm : absNorm (Ideal.span {linearPrime}) = 5 := by
  have E : numerator 1 1 1 = linearPrime := by simp [numerator,linearPrime]
  have H := numerator_norm 1 1 1
  rw [E] at H
  rw [Ideal.absNorm_span_singleton,H]
  norm_num [weightedCubic]

theorem quadratic_norm : absNorm (Ideal.span {quadraticPrime}) = 25 := by
  rw [Ideal.absNorm_span_singleton,pi_norm]
  decide

private theorem residuePrime_of_norm_five (P : Ideal O) [P.IsPrime] [NeZero P]
    (H : absNorm P=5) : rationalPrime P=5 := by
  have D := Int.absNorm_under_dvd_absNorm P
  rw [H] at D
  exact (Nat.prime_dvd_prime_iff_eq (rationalPrime_prime P) (by decide : Nat.Prime 5)).mp D

theorem prime_linear : Prime linearPrime := by
  apply Ideal.prime_of_irreducible_absNorm_span
  · intro H
    simpa [H,Ideal.span_zero] using linear_norm
  · rw [linear_norm]
    exact (Nat.irreducible_iff_nat_prime _).mpr (by decide)

theorem norm_five_ideal (P : Ideal O) (H : absNorm P=5) :
    P = Ideal.span {linearPrime} := by
  have h5 : Nat.Prime (absNorm P) := by rw [H]; decide
  letI : P.IsPrime := Ideal.isPrime_of_irreducible_absNorm ((Nat.irreducible_iff_nat_prime _).mpr h5)
  letI : NeZero P := ⟨fun z => by simpa [z] using H⟩
  letI : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance (NeZero.ne _)
  have rp := residuePrime_of_norm_five P H
  letI : CharP (O ⧸ P) 5 := by
    rw [← (show ringChar (O ⧸ P) = rationalPrime P from Ideal.ringChar_quot P).trans rp]
    exact ringChar.charP _
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f : ZMod 5 →+* O ⧸ P := ZMod.castHom (dvd_refl 5) _
  letI : Finite (O ⧸ P) := (Ideal.absNorm_ne_zero_iff P).mp (by rw [H]; decide)
  have surj : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr ⟨f.injective,
      by simpa [Ideal.absNorm_apply,Submodule.cardQuot_apply] using H.symm⟩).surjective
  obtain ⟨a,E⟩ := surj (Ideal.Quotient.mk P root)
  have F : cubic a = 0 := by
    apply f.injective
    have C := congrArg (Ideal.Quotient.mk P) root_relation
    simp only [cubic,map_add,map_mul,map_pow,map_one,map_ofNat,map_zero] at C ⊢
    rw [E]
    exact C
  have A : a=1 := (show ∀ x : ZMod 5, cubic x=0 → x=1 by decide) a F
  have l : linearPrime ∈ P := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simp [linearPrime,← E,A]
  have max : (Ideal.span {linearPrime}).IsMaximal :=
    (Ideal.span_singleton_prime prime_linear.ne_zero).mpr prime_linear |>.isMaximal
      (by simp [prime_linear.ne_zero])
  exact (max.eq_of_le (Ideal.IsPrime.ne_top (inferInstance : P.IsPrime))
    (by simpa only [Ideal.span_singleton_le_iff_mem] using l)).symm

theorem linear_not_dvd_quadratic : ¬linearPrime ∣ quadraticPrime := by
  intro H
  have five : linearPrime ∣ (5:O) := five_product ▸ dvd_mul_right _ _
  have E : quadraticPrime = 7-linearPrime*(root+3) := by
    change classRep .pi = _
    rw [pi_value,linearPrime]
    ring
  have seven : linearPrime ∣ (7:O) := by
    have X : quadraticPrime+linearPrime*(root+3) = 7 := by rw [E]; ring
    exact X ▸ dvd_add H (dvd_mul_right _ _)
  have one : linearPrime ∣ (1:O) := by
    have X : (1:O)=3*5-2*7 := by norm_num
    rw [X]
    exact dvd_sub (dvd_mul_of_dvd_right five _) (dvd_mul_of_dvd_right seven _)
  exact prime_linear.not_isUnit (isUnit_iff_dvd_one.mpr one)

theorem prime_quadratic : Prime quadraticPrime := by
  apply Irreducible.prime
  refine ⟨?_,?_⟩
  · intro h
    have J := h.map (Algebra.norm ℤ : O →* ℤ)
    rw [pi_norm] at J
    exact (by decide : ¬ (25:ℤ) ∣ 1) (isUnit_iff_dvd_one.mp J)
  · intro a b E
    by_contra! nonunits
    let x := absNorm (Ideal.span {a})
    let y := absNorm (Ideal.span {b})
    have xy : x*y=25 := by
      change absNorm (Ideal.span {a})*absNorm (Ideal.span {b})=25
      rw [← map_mul,Ideal.span_singleton_mul_span_singleton,← E,quadratic_norm]
    have x1 : x≠1 := fun h => nonunits.1
      (Ideal.span_singleton_eq_top.mp (Ideal.absNorm_eq_one_iff.mp h))
    have y1 : y≠1 := fun h => nonunits.2
      (Ideal.span_singleton_eq_top.mp (Ideal.absNorm_eq_one_iff.mp h))
    have xb : x ≤ 25 := Nat.le_of_dvd (by decide) ⟨y,xy.symm⟩
    have yb : y ≤ 25 := Nat.le_of_dvd (by decide) ⟨x,by rw [mul_comm,xy]⟩
    have x5 : x=5 := by
      let i : Fin 26 := ⟨x,by omega⟩
      let j : Fin 26 := ⟨y,by omega⟩
      exact (show ∀ i j : Fin 26, i.val*j.val=25 → i.val≠1 → j.val≠1 → i.val=5
        by decide) i j xy x1 y1
    have span := norm_five_ideal (Ideal.span {a}) x5
    have H : linearPrime ∣ a := by
      rw [← Ideal.mem_span_singleton,← span]
      exact Ideal.subset_span (by simp)
    exact linear_not_dvd_quadratic (E.symm ▸ dvd_mul_of_dvd_left H b)

theorem quadratic_rationalPrime : rationalPrime (Ideal.span {quadraticPrime}) = 5 := by
  let P := Ideal.span {quadraticPrime}
  letI : P.IsPrime := (Ideal.span_singleton_prime prime_quadratic.ne_zero).mpr prime_quadratic
  letI : NeZero P := ⟨by simp [P,prime_quadratic.ne_zero]⟩
  have pd := Int.absNorm_under_dvd_absNorm P
  change rationalPrime P ∣ absNorm P at pd
  rw [show absNorm P=25 from quadratic_norm] at pd
  have p := rationalPrime_prime P
  exact (Nat.prime_dvd_prime_iff_eq p (by decide : Nat.Prime 5)).mp
    (p.dvd_of_dvd_pow (n:=2) pd)

theorem primes_over_five (P : Ideal O) [P.IsPrime] [NeZero P]
    (h : rationalPrime P=5) :
    P=Ideal.span {linearPrime} ∨ P=Ideal.span {quadraticPrime} := by
  have f : (5:O) ∈ P := by
    apply (cast_mem_prime_iff P 5).mpr
    rw [h]
    exact dvd_refl _
  have t : linearPrime * quadraticPrime ∈ P :=
    (show linearPrime*quadraticPrime=5 from five_product) ▸ f
  have max := Ideal.IsPrime.isMaximal (inferInstance : P.IsPrime) (NeZero.ne P)
  rcases (inferInstance : P.IsPrime).mem_or_mem t with L | Q
  · left
    exact ((Ideal.span_singleton_prime prime_linear.ne_zero).mpr prime_linear
      |>.isMaximal (by simp [prime_linear.ne_zero])
      |>.eq_of_le (inferInstance : P.IsPrime).ne_top
        (by simpa only [Ideal.span_singleton_le_iff_mem] using L)).symm
  · right
    exact ((Ideal.span_singleton_prime prime_quadratic.ne_zero).mpr prime_quadratic
      |>.isMaximal (by simp [prime_quadratic.ne_zero])
      |>.eq_of_le (inferInstance : P.IsPrime).ne_top
        (by simpa only [Ideal.span_singleton_le_iff_mem] using Q)).symm

theorem quadratic_not_dvd_of_not_five {A B : ℤ} (ha : ¬ (5:ℤ) ∣ A) :
    ¬quadraticPrime ∣ numerator (-5) A B := by
  intro H
  let P := Ideal.span {quadraticPrime}
  have Q : numerator (-5) A B ∈ P := Ideal.mem_span_singleton.mpr H
  have Z : (5:O) ∈ P := by
    apply (cast_mem_prime_iff P 5).mpr
    rw [quadratic_rationalPrime]
    exact dvd_refl _
  have A0 : (A:O) ∈ P := by
    have Z' := P.mul_mem_right ((B:O)^2*root) Z
    have X := P.sub_mem Q Z'
    simpa [numerator,mul_assoc,sub_eq_add_neg] using X
  apply ha
  have D := (cast_mem_prime_iff P A).mp A0
  rwa [quadratic_rationalPrime] at D

theorem quadratic_exact_once {A B : ℤ} (cop : IsCoprime A B) (ha : (5:ℤ) ∣ A) :
    quadraticPrime ∣ numerator (-5) A B ∧ ¬quadraticPrime^2 ∣ numerator (-5) A B := by
  obtain ⟨k,E⟩ := ha
  have nb : ¬ (5:ℤ) ∣ B := by
    intro H
    exact (by decide : ¬ (5:ℤ) ∣ 1)
      (isUnit_iff_dvd_one.mp ((cop.of_isCoprime_of_dvd_left ⟨k,E⟩).isUnit_of_dvd H))
  let P := Ideal.span {quadraticPrime}
  letI : P.IsPrime := (Ideal.span_singleton_prime prime_quadratic.ne_zero).mpr prime_quadratic
  letI : NeZero P := ⟨by simp [P,prime_quadratic.ne_zero]⟩
  let z : O := (k:O)+(B:O)^2*root
  have notz : ¬quadraticPrime ∣ z := by
    intro H
    have p : Prime (5:ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    obtain ⟨r,s,S⟩ := ((p.coprime_iff_not_dvd.mpr nb).symm.pow_left (m:=2))
    have X : Ideal.Quotient.mk P root = ((r*(-k):ℤ):O ⧸ P) := by
      apply root_of_linear_relation P (A:= -k) (D:=B^2) (r:=r) (s:=s)
      · simpa [P,quadratic_rationalPrime] using S
      · have Z : z ∈ P := Ideal.mem_span_singleton.mpr H
        have E : ((-k:ℤ):O)-((B^2:ℤ):O)*root = -z := by simp [z]; ring
        rw [E]
        exact P.neg_mem Z
    have Eq := norm_of_integral_residue P X
    change absNorm (Ideal.span {quadraticPrime}) = rationalPrime (Ideal.span {quadraticPrime}) at Eq
    rw [quadratic_norm,quadratic_rationalPrime] at Eq
    contradiction
  have notlin : ¬quadraticPrime ∣ linearPrime := by
    intro h
    have H := absNorm_dvd_absNorm_of_le (Ideal.span_singleton_le_span_singleton.mpr h :
      Ideal.span {linearPrime} ≤ Ideal.span {quadraticPrime})
    rw [quadratic_norm,linear_norm] at H
    exact (by decide : ¬ (25:ℕ) ∣ 5) H
  have N : numerator (-5) A B = quadraticPrime*(linearPrime*z) := by
    calc
      _ = (5:O)*z := by simp [numerator,E,z]; ring
      _ = _ := by
        change (5:O)*z = classRep .pi*(linearPrime*z)
        rw [← show linearPrime*classRep .pi = (5:O) from five_product]
        ring
  refine ⟨⟨_,N⟩,?_⟩
  intro q
  obtain ⟨t,T⟩ := q
  rw [N,pow_two,mul_assoc] at T
  have D := mul_left_cancel₀ prime_quadratic.ne_zero T
  exact (prime_quadratic.dvd_mul.mp ⟨t,D⟩).elim notlin notz

#print axioms prime_linear
#print axioms prime_quadratic
#print axioms primes_over_five
#print axioms quadratic_exact_once
end
end BinaryTraceDescent.CubicField

