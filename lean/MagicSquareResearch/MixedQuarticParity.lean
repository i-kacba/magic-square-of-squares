import MagicSquareResearch.MixedQuarticOrderDescent
import MagicSquareResearch.MixedKummerRelativeMumford

/-! Recover the exceptional ideal-exponent parities from the absolute norm. -/
namespace MixedQuarticOrder

open Ideal NumberField UniqueFactorizationMonoid IsDedekindDomain
open MagicSquareCenter.MixedKummerRelative (GoodPlace principal_factor_even)
open scoped NumberField BigOperators Classical

noncomputable section

private theorem norm_factorization_on {I : Ideal O} (I0 : I ≠ ⊥)
    {S : Finset (Ideal O)} (cover : (normalizedFactors I).toFinset ⊆ S) (p : ℕ) :
    (absNorm I).factorization p =
      ∑ P ∈ S, idealExponent I P * (absNorm P).factorization p := by
  let F := (normalizedFactors I).toFinset
  have E : absNorm I = ∏ P ∈ F, (absNorm P)^idealExponent I P := by
    have H : I = ∏ P ∈ F, P^idealExponent I P := by
      change I = ∏ P ∈ F, P^(normalizedFactors I).count P
      rw [← Finset.prod_multiset_count, Ideal.prod_normalizedFactors_eq_self I0]
    conv_lhs => rw [H]
    simp only [map_prod, map_pow]
  rw [← Finset.sum_subset cover]
  · rw [E, Nat.factorization_prod_apply]
    · simp only [F, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id]
    · intro P hP
      have prime := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
      exact pow_ne_zero _ (Ideal.absNorm_eq_zero_iff.not.mpr prime.ne_zero)
  · intro P _ absent
    have Z : idealExponent I P = 0 :=
      Multiset.count_eq_zero_of_notMem (fun H => absent (Multiset.mem_toFinset.mpr H))
    rw [Z, zero_mul]

private theorem factorization_zero_off_prime {P : Ideal O} (prime : Prime P)
    {p : ℕ} (hp : p.Prime) (away : (p : O) ∉ P) :
    (absNorm P).factorization p = 0 := by
  let : P.IsPrime := Ideal.isPrime_of_prime prime
  let : NeZero P := ⟨prime.ne_zero⟩
  let q := absNorm (Ideal.under ℤ P)
  have hq : q.Prime := Nat.absNorm_under_prime P
  let : P.LiesOver (Ideal.span {(q : ℤ)}) := by dsimp [q]; infer_instance
  apply Nat.factorization_eq_zero_of_not_dvd
  intro dvd
  rw [← Ideal.pow_inertiaDeg q P] at dvd
  have eq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow dvd)
  apply away
  rw [eq]
  exact Int.absNorm_under_mem P

private theorem even_sum {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (H : ∀ i ∈ S, Even (f i)) : Even (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S absent ih =>
    rw [Finset.sum_insert absent]
    exact (H i (Finset.mem_insert_self _ _)).add (ih fun j hj => H j (Finset.mem_insert_of_mem hj))

/-- If the absolute norm is a square, the sum of the exponents at the
exceptional degree-one primes above a rational prime is even. -/
private theorem even_exception_sum {I : Ideal O} (I0 : I ≠ ⊥) (N : IsSquare (absNorm I))
    {p : ℕ} (hp : p.Prime) (T : Finset (Ideal O))
    (normT : ∀ P ∈ T, absNorm P = p)
    (evenOther : ∀ P : Ideal O, Prime P → (p : O) ∈ P → P ∉ T → Even (idealExponent I P)) :
    Even (∑ P ∈ T, idealExponent I P) := by
  let F := (normalizedFactors I).toFinset
  let S := F ∪ T
  let f (P : Ideal O) := idealExponent I P * (absNorm P).factorization p
  have cover : F ⊆ S := Finset.subset_union_left
  have sub : T ⊆ S := Finset.subset_union_right
  have H : Even (∑ P ∈ S, f P) := by
    change Even (∑ P ∈ S, idealExponent I P * (absNorm P).factorization p)
    rw [← norm_factorization_on I0 cover p]
    obtain ⟨n, hn⟩ := N.exists_sq
    rw [hn, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
    exact ⟨n.factorization p, by omega⟩
  have rest : Even (∑ P ∈ S \ T, f P) := by
    apply even_sum
    intro P hP
    obtain ⟨m, out⟩ := Finset.mem_sdiff.mp hP
    have inF : P ∈ F := (Finset.mem_union.mp m).resolve_right out
    have prime := prime_of_normalized_factor P (Multiset.mem_toFinset.mp inF)
    by_cases above : (p : O) ∈ P
    · exact (evenOther P prime above out).mul_right _
    · simp [f, factorization_zero_off_prime prime hp above]
  have split := Finset.sum_sdiff (f := f) sub
  have parity : Even (∑ P ∈ T, f P) := by
    obtain ⟨a, ha⟩ := H
    obtain ⟨b, hb⟩ := rest
    refine ⟨a-b, ?_⟩
    omega
  have sumEq : (∑ P ∈ T, f P) = ∑ P ∈ T, idealExponent I P := by
    apply Finset.sum_congr rfl
    intro P hP
    simp [f, normT P hP, hp.factorization_self]
  rwa [sumEq] at parity

/-- A generator of the prime belonging to the repeated factor at 37. -/
def piThirtySeven : O := expand ![0,-2,-1,0]

theorem norm_piThirtySeven : Algebra.norm ℤ piThirtySeven = 37 := by
  rw [piThirtySeven, norm_expand]
  decide

theorem bad_prime_above_thirtySeven {P : Ideal O} (hP : P.IsPrime)
    (above : (37 : O) ∈ P) (bad : thetaInt - 11 ∈ P) :
    P = Ideal.span {piThirtySeven} := by
  let : P.IsPrime := hP
  let f := Ideal.Quotient.mk P
  have H37 : (37 : O ⧸ P) = 0 := by
    simpa only [map_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr above : f 37 = 0)
  have theta11 : f thetaInt = 11 := by
    have H : f (thetaInt - 11) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr bad
    simpa only [map_sub, map_ofNat, sub_eq_zero] using H
  have sixtyFour : (64 : O ⧸ P) ≠ 0 := by
    intro h64
    have bezout : (1 : O ⧸ P) = 11*64 - 19*37 := by ring
    exact (one_ne_zero : (1 : O ⧸ P) ≠ 0) (by rw [bezout, h64, H37]; ring)
  have E := scaled_residue f (![0,-2,-1,0] : Fin 4 → ℤ)
  rw [theta11] at E
  have calcResidue :
      residueEval (![0,-2,-1,0] : Fin 4 → ℤ) (11 : O ⧸ P) = 32*37 := by
    norm_num [residueEval, scalePolys, Fin.sum_univ_four, Matrix.cons_val_two,
      Matrix.cons_val_three]
  rw [calcResidue, H37, mul_zero] at E
  have mem : piThirtySeven ∈ P :=
    Ideal.Quotient.eq_zero_iff_mem.mp ((mul_eq_zero.mp E).resolve_left sixtyFour)
  exact eq_span_of_mem_prime_norm (by decide : Nat.Prime 37) hP mem
    (by rw [norm_piThirtySeven]; decide)

/-- The integral input satisfies the exponent hypotheses of the global mask
theorem. The norm supplies the missing parities at 2, 3 and 37. -/
theorem parities_of_good_places {gamma : O} (gn : gamma ≠ 0)
    (localSquare : ∀ v : HeightOneSpectrum O, GoodPlace v → IsSquare (v.valuation K (gamma : K)))
    (normSquare : IsSquare (absNorm (Ideal.span {gamma}))) :
    ∃ d : Fin 2,
      idealExponent (Ideal.span {gamma}) dyadicOne % 2 = d.val ∧
      idealExponent (Ideal.span {gamma}) dyadicTwo % 2 = d.val ∧
      ∀ P : Ideal O, Prime P → P ≠ dyadicOne → P ≠ dyadicTwo →
        Even (idealExponent (Ideal.span {gamma}) P) := by
  let I := Ideal.span {gamma}
  have I0 : I ≠ ⊥ := by simpa [I] using gn
  have p2 : Nat.Prime 2 := by decide
  have p3 : Nat.Prime 3 := by decide
  have p37 : Nat.Prime 37 := by decide
  have evenGood (v : HeightOneSpectrum O) (good : GoodPlace v) :
      Even (idealExponent I v.asIdeal) :=
    principal_factor_even v gn (localSquare v good)
  let A := Ideal.span {piThree}
  let B := Ideal.span {piThirtySeven}
  have e3 : Even (idealExponent I A) := by
    have E := even_exception_sum I0 normSquare p3 {A}
      (fun P m => by
        rw [Finset.mem_singleton.mp m]
        change absNorm (Ideal.span {piThree}) = 3
        rw [absNorm_span_singleton, norm_piThree]
        decide)
      (fun P prime above absent => by
        have h := prime_above_three (Ideal.isPrime_of_prime prime) above
        exact (absent (Finset.mem_singleton.mpr h)).elim)
    simpa using E
  have e37 : Even (idealExponent I B) := by
    have E := even_exception_sum I0 normSquare p37 {B}
      (fun P m => by
        rw [Finset.mem_singleton.mp m]
        change absNorm (Ideal.span {piThirtySeven}) = 37
        rw [absNorm_span_singleton, norm_piThirtySeven]
        decide)
      (fun P prime above absent => by
        let v : HeightOneSpectrum O := ⟨P, Ideal.isPrime_of_prime prime, prime.ne_zero⟩
        apply evenGood v
        refine Or.inr ⟨above, fun bad => absent (Finset.mem_singleton.mpr ?_)⟩
        exact bad_prime_above_thirtySeven v.isPrime above bad)
    simpa using E
  have e2 : Even (idealExponent I dyadicOne + idealExponent I dyadicTwo) := by
    have E := even_exception_sum I0 normSquare p2 {dyadicOne, dyadicTwo}
      (fun P m => by
        rcases Finset.mem_insert.mp m with h | h
        · rw [h]; exact dyadic_ideal_norms.1
        · rw [Finset.mem_singleton.mp h]; exact dyadic_ideal_norms.2)
      (fun P prime above absent => by
        rcases prime_above_two (Ideal.isPrime_of_prime prime) above with h | h
        · exact (absent (Finset.mem_insert.mpr (Or.inl h))).elim
        · exact (absent (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))).elim)
    have distinct : dyadicOne ≠ dyadicTwo := dyadic_ideals_distinct
    simpa [Finset.sum_insert, distinct] using E
  refine ⟨⟨idealExponent I dyadicOne % 2, Nat.mod_lt _ (by decide)⟩, rfl, ?_, ?_⟩
  · change idealExponent I dyadicTwo % 2 = idealExponent I dyadicOne % 2
    obtain ⟨k, hk⟩ := e2
    omega
  · intro P prime n1 n2
    let v : HeightOneSpectrum O := ⟨P, Ideal.isPrime_of_prime prime, prime.ne_zero⟩
    have away2 : (2 : O) ∉ P := fun H =>
      (prime_above_two v.isPrime H).elim n1 n2
    by_cases over3 : (3 : O) ∈ P
    · have eq : P = A := prime_above_three v.isPrime over3
      rw [eq]
      exact e3
    · by_cases over37 : (37 : O) ∈ P
      · by_cases bad : thetaInt - 11 ∈ P
        · have eq : P = B := bad_prime_above_thirtySeven v.isPrime over37 bad
          rw [eq]
          exact e37
        · exact evenGood v (Or.inr ⟨over37, bad⟩)
      · exact evenGood v (Or.inl ⟨away2, over3, over37⟩)

/-- Clear denominators by a square, recover the integral mask, and transport
its square factor back to the quartic field. -/
theorem global_masks_of_good_places {beta : K} (bn : beta ≠ 0)
    (localSquare : ∀ v : HeightOneSpectrum O, GoodPlace v → IsSquare (v.valuation K beta))
    (normSquare : IsSquare |Algebra.norm ℚ beta|) :
    ∃ (a b c d : Fin 2) (z : K),
      beta = (-1 : K)^a.val * theta^b.val * (eta : K)^c.val *
        ((piOne : K)*(piTwo : K))^d.val * z^2 := by
  obtain ⟨n,s,hs,hbeta⟩ := IsFractionRing.div_surjective O beta
  have sn : (s : K) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hs
  let gamma := n*s
  have clear : (gamma : K) = beta*(s : K)^2 := by
    change (n : K)*(s : K) = beta*(s : K)^2
    rw [← hbeta]
    field_simp [sn]
  have gn : gamma ≠ 0 := by
    intro E
    have H : (gamma : K) ≠ 0 := clear.symm ▸ mul_ne_zero bn (pow_ne_zero _ sn)
    exact H (by simp [E])
  have localGamma (v : HeightOneSpectrum O) (good : GoodPlace v) :
      IsSquare (v.valuation K (gamma : K)) := by
    rw [clear, map_mul, map_pow]
    exact (localSquare v good).mul ((isSquare_iff_exists_sq _).mpr ⟨_, rfl⟩)
  have normGamma : IsSquare (absNorm (Ideal.span {gamma})) := by
    apply Rat.isSquare_natCast_iff.mp
    rw [absNorm_span_singleton]
    have absNormCast :
        (((Algebra.norm ℤ gamma).natAbs : ℕ) : ℚ) = |Algebra.norm ℚ (gamma : K)| := by
      rw [← Algebra.coe_norm_int, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [absNormCast, clear, map_mul, map_pow, abs_mul, abs_pow]
    exact normSquare.mul ((isSquare_iff_exists_sq _).mpr ⟨_, rfl⟩)
  obtain ⟨d,h1,h2,h⟩ := parities_of_good_places gn localGamma normGamma
  obtain ⟨a,b,c,u,hu⟩ := global_masks_of_parities gn d h1 h2 h
  have lifted :
      (gamma : K) = (-1 : K)^a.val * theta^b.val * (eta : K)^c.val *
        ((piOne : K)*(piTwo : K))^d.val * (u : K)^2 := by
    simpa only [map_mul, map_pow, map_neg, map_one, coe_thetaInt] using
      congrArg (algebraMap O K) hu
  refine ⟨a,b,c,d,(u : K)/(s : K),?_⟩
  calc
    beta = (gamma : K)/(s : K)^2 := (eq_div_iff (pow_ne_zero _ sn)).mpr clear.symm
    _ = _ := by rw [lifted, div_pow, mul_div_assoc]

#print axioms norm_piThirtySeven
#print axioms bad_prime_above_thirtySeven
#print axioms parities_of_good_places
#print axioms global_masks_of_good_places

end
end MixedQuarticOrder

