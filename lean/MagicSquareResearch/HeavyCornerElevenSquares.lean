import MagicSquareResearch.HeavyCornerElevenUnits
import MagicSquareResearch.HeavyCornerElevenResidue

/-! Ideal exponent parity and its translation to the square numerator of X₁(11). -/
namespace HeavyCornerEleven.CubicField

open Ideal NumberField UniqueFactorizationMonoid
open scoped NumberField BigOperators Classical

noncomputable section

local instance : IsPrincipalIdealRing O := pid

def supp (I : Ideal O) : Finset (Ideal O) :=
  (normalizedFactors I).toFinset

def exponent (I P : Ideal O) : ℕ :=
  (normalizedFactors I).count P

theorem factor_prime {I P : Ideal O} (h : P ∈ supp I) : Prime P :=
  prime_of_normalized_factor P (Multiset.mem_toFinset.mp h)

theorem factor_contains {I P : Ideal O} (h : P ∈ supp I) : I ≤ P :=
  Ideal.dvd_iff_le.mp (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp h))

theorem ideal_product {I : Ideal O} (h : I ≠ ⊥) :
    I = ∏ P ∈ supp I, P ^ exponent I P := by
  change I = ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P
  rw [← Finset.prod_multiset_count,Ideal.prod_normalizedFactors_eq_self h]

theorem norm_factorization {I : Ideal O} (h : I ≠ ⊥) (p : ℕ) :
    (absNorm I).factorization p =
      ∑ P ∈ supp I, exponent I P * (absNorm P).factorization p := by
  have E : absNorm I = ∏ P ∈ supp I, (absNorm P)^exponent I P := by
    conv_lhs => rw [ideal_product h]
    simp only [map_prod,map_pow]
  rw [E,Nat.factorization_prod_apply]
  · simp [Nat.factorization_pow,Finsupp.smul_apply]
  · intro P hP
    exact pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.mpr (factor_prime hP).ne_zero)

theorem factorization_zero_of_other_prime (Q : Ideal O) [Q.IsPrime] [NeZero Q]
    {p : ℕ} (pPrime : p.Prime) (diff : p ≠ rationalPrime Q) :
    (absNorm Q).factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro H
  letI : Q.LiesOver (Ideal.span {(rationalPrime Q:ℤ)}) := by
    unfold rationalPrime
    infer_instance
  rw [← Ideal.pow_inertiaDeg (rationalPrime Q) Q] at H
  exact diff ((Nat.prime_dvd_prime_iff_eq pPrime (rationalPrime_prime Q)).mp
    (pPrime.dvd_of_dvd_pow H))

private theorem count_even {A B : ℤ} {P : Ideal O}
    (cop : IsCoprime A B) :
    let I := Ideal.span {numerator 2 A B}
    I ≠ ⊥ → P ∈ supp I → IsSquare (absNorm I) → Even (exponent I P) := by
  intro I I0 hP hN
  letI : P.IsPrime := Ideal.isPrime_of_prime (factor_prime hP)
  letI : NeZero P := ⟨(factor_prime hP).ne_zero⟩
  let p := rationalPrime P
  have pp : p.Prime := rationalPrime_prime P
  have hBeta : numerator 2 A B ∈ P :=
    factor_contains hP (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨NP, unique⟩ : absNorm P=p ∧ ∀ Q ∈ supp I, rationalPrime Q=p → Q=P := by
    by_cases two : p=2
    · have R := prime_over_two P two
      refine ⟨by rw [R,ideal_root_norm,two],?_⟩
      intro Q hQ same
      letI : Q.IsPrime := Ideal.isPrime_of_prime (factor_prime hQ)
      exact (prime_over_two Q (same.trans two)).trans R.symm
    · have hd : ¬ (p:ℤ)∣2 := by
        intro H
        exact two ((Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 2)).mp (by exact_mod_cast H))
      obtain ⟨D,E⟩ := norm_and_uniqueness_away_from_twist P cop hBeta hd
      exact ⟨D,fun Q hQ S => E Q S (factor_contains hQ (Ideal.subset_span (Set.mem_singleton _)))⟩
  have eq := norm_factorization I0 p
  have E : (absNorm I).factorization p = exponent I P := by
    rw [eq,Finset.sum_eq_single P]
    · rw [NP,pp.factorization_self,mul_one]
    · intro Q hQ QP
      letI : Q.IsPrime := Ideal.isPrime_of_prime (factor_prime hQ)
      letI : NeZero Q := ⟨(factor_prime hQ).ne_zero⟩
      have ne : p ≠ rationalPrime Q := fun H => QP (unique Q hQ H.symm)
      rw [factorization_zero_of_other_prime Q pp ne,mul_zero]
    · exact fun H => (H hP).elim
  obtain ⟨n,Hn⟩ := (isSquare_iff_exists_sq _).mp hN
  rw [Hn,Nat.factorization_pow,Finsupp.smul_apply] at E
  simp only [nsmul_eq_mul] at E
  exact ⟨n.factorization p,by omega⟩

set_option maxHeartbeats 650000 in
theorem numerator_ne_zero {d A B : ℤ} (d0 : d ≠ 0) (B0 : B ≠ 0) :
    numerator d A B ≠ 0 := by
  intro h
  have E : interpret root (((A:ℤ):O), ((-d*B^2:ℤ):O), ((0:ℤ):O)) =
      interpret root (((0:ℤ):O),((0:ℤ):O),((0:ℤ):O)) := by
    simpa [interpret,numerator,sub_eq_add_neg] using h
  have Z : (A,-d*B^2,(0:ℤ)) = (0,0,0) := @interpret_injective (A,-d*B^2,0) (0,0,0) E
  have p := congrArg (fun t : Coeffs ℤ => t.2.1) Z
  exact (mul_ne_zero (neg_ne_zero.mpr d0) (pow_ne_zero _ B0)) p

theorem reconstruct_sq {I Q : Ideal O} (I0 : I ≠ ⊥) {e : ℕ}
    (eQ : exponent I Q = e) (h : e ≤ 1)
    (even : ∀ P ∈ supp I, P ≠ Q → Even (exponent I P)) :
    ∃ J : Ideal O, I = Q^e * J^2 := by
  let j := fun P : Ideal O => P ^ (exponent I P / 2)
  refine ⟨(supp I).prod j,?_⟩
  have eq : I = ∏ P ∈ supp I, (if P=Q then Q^e else 1)*j P^2 := by
    conv_lhs => rw [ideal_product I0]
    apply Finset.prod_congr rfl
    intro P HP
    by_cases same : P=Q
    · subst P
      have z : e/2=0 := by omega
      simp only [j,eQ,z,if_true,pow_zero,one_pow,mul_one]
    · obtain ⟨x,Hx⟩ := even P HP same
      have E : exponent I P = exponent I P/2*2 := by omega
      simp only [if_neg same,one_mul,j,← pow_mul]
      rw [← E]
  have product : (∏ P ∈ supp I, if P=Q then Q^e else 1) = Q^e := by
    by_cases hp : Q ∈ supp I
    · exact Finset.prod_ite_eq_of_mem' (supp I) Q (fun _ => Q^e) hp
    · have z : e=0 := eQ.symm.trans (Multiset.count_eq_zero_of_notMem
        (fun H => hp (Multiset.mem_toFinset.mpr H)))
      simp [z]
  calc
    I = _ := eq
    _ = _ := by rw [Finset.prod_mul_distrib,product,Finset.prod_pow]

theorem unit_and_square_of_ideal {β q : O} {C : ℤ} {e : ℕ}
    (qpos : 0 < Algebra.norm ℤ q)
    (Ceq : Algebra.norm ℤ β = C^2)
    (β0 : β ≠ 0) (fact : ∃ J : Ideal O, Ideal.span {β} = (Ideal.span {q})^e * J^2) :
    ∃ (u : Oˣ) (z : O), Algebra.norm ℤ (u:O) = 1 ∧ β = (u:O)*q^e*z^2 := by
  obtain ⟨J,H⟩ := fact
  obtain ⟨z,hz⟩ := IsPrincipalIdealRing.principal J
  rw [hz,Ideal.submodule_span_eq,Ideal.span_singleton_pow,Ideal.span_singleton_pow,
    Ideal.span_singleton_mul_span_singleton] at H
  obtain ⟨u,U⟩ := (Ideal.span_singleton_eq_span_singleton.mp H).symm
  have B : β = (u:O)*q^e*z^2 := by
    rw [← U]
    ring
  refine ⟨u,z,?_ ,B⟩
  have z0 : z ≠ 0 := fun Z => β0 (by simp [B,Z])
  have zn := (Algebra.norm_ne_zero_iff_of_basis integerBasis).mpr z0
  have normU := u.isUnit.map (Algebra.norm ℤ : O →* ℤ)
  rcases Int.isUnit_iff.mp normU with H | H
  · exact H
  · rw [B,map_mul,map_mul,map_pow,map_pow,H] at Ceq
    have pos : 0 < (Algebra.norm ℤ q)^e * (Algebra.norm ℤ z)^2 :=
      mul_pos (pow_pos qpos _) (sq_pos_of_ne_zero zn)
    nlinarith only [Ceq,pos,sq_nonneg C]


theorem numerator_square {A B C : ℤ} (cop : IsCoprime A B) (B0 : B ≠ 0)
    (HC : C^2=normForm A (B^2)) : ∃ z : O, numerator 2 A B = z^2 := by
  let I := Ideal.span {numerator 2 A B}
  have nz := numerator_ne_zero (d:=2) (A:=A) (by decide) B0
  have I0 : I ≠ ⊥ := by simp [I,nz]
  have N : Algebra.norm ℤ (numerator 2 A B) = C^2 := (numerator_norm A B).trans HC.symm
  have SN : IsSquare (absNorm I) := by
    change IsSquare (absNorm (Ideal.span {numerator 2 A B}))
    rw [Ideal.absNorm_span_singleton,N,Int.natAbs_pow]
    exact (isSquare_iff_exists_sq _).mpr ⟨_,rfl⟩
  have E : exponent I (Ideal.span {(1:O)}) = 0 := by
    apply Multiset.count_eq_zero_of_notMem
    intro mem
    have H := factor_prime (Multiset.mem_toFinset.mpr mem : Ideal.span {(1:O)} ∈ supp I)
    exact H.not_isUnit (by simp [Ideal.isUnit_iff])
  have qpos : 0 < Algebra.norm ℤ (1:O) := by simp
  obtain ⟨u,z,Un,Z⟩ := unit_and_square_of_ideal qpos N nz
    (reconstruct_sq I0 E (by decide) fun P H _ => count_even cop I0 H SN)
  simp only [pow_zero,mul_one] at Z
  rcases norm_one_unit_classes u Un with ⟨v,V⟩ | ⟨v,V⟩
  · exact ⟨v*z,by rw [Z,V]; ring⟩
  · have E : numerator 2 A B =
        interpret root (mapCoeffs (Int.castRingHom O) (1,-1,0)) * (v*z)^2 := by
      rw [Z,V]
      simp only [theta,mapCoeffs,interpret,map_one,map_zero,map_neg]
      ring
    obtain ⟨⟨a,b,c⟩,S⟩ := numeral_representation (1,-1,0) E
    exact (theta_incompatible cop HC S).elim

#print axioms numerator_square
end
end HeavyCornerEleven.CubicField

