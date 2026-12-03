import MagicSquareResearch.Edge01SelmerImage
import MagicSquareResearch.Edge01SelmerImageNormRows
import MagicSquareResearch.EdgeDescent
import Mathlib.Data.Nat.Factorization.Induction

/-! The six finite valuations of the rational component of the Edge01 evaluation. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImageRational

open IsDedekindDomain NumberField Edge01SelmerImage Edge01Abel Edge01SelmerRank
open MagicSquareCenter.MixedDyadicDivisors (SquareClasses squareClass)
open scoped NumberField
noncomputable section

def primes : Fin 6 → ℕ := ![2,3,5,7,11,17]
theorem prime_at (i : Fin 6) : (primes i).Prime := by fin_cases i <;> decide

def rationalPlace (p : ℕ) (hp : p.Prime) : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.span {(p : 𝓞 ℚ)}
  isPrime := by
    apply (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
    apply (MulEquiv.prime_iff Rat.ringOfIntegersEquiv).mp
    simpa only [map_natCast] using Nat.prime_iff_prime_int.mp hp
  ne_bot := fun e => hp.ne_zero (by exact_mod_cast Ideal.span_singleton_eq_bot.mp e)

theorem mem_rationalPlace {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (a : 𝓞 ℚ)∈(rationalPlace p hp).asIdeal ↔ p∣a := by
  change _ ∈ Ideal.span {_} ↔ _
  rw [Ideal.mem_span_singleton]
  constructor
  · intro h
    have H := map_dvd Rat.ringOfIntegersEquiv h
    simpa only [map_natCast,Int.natCast_dvd_natCast] using H
  · exact fun ⟨k,e⟩ => ⟨k,by exact_mod_cast e⟩

theorem good_rationalPlace {p : ℕ} (hp : p.Prime) (outside : ∀ i, primes i≠p) :
    GoodPlace (rationalPlace p hp) := by
  have H (i : Fin 6) : (primes i : 𝓞 ℚ)∉(rationalPlace p hp).asIdeal := by
    rw [mem_rationalPlace]
    intro h
    exact outside i (((Nat.prime_dvd_prime_iff_eq hp (prime_at i)).mp h).symm)
  exact ⟨H 0,H 1,H 2,H 3,H 4,H 5⟩

/-- The project uses multiplicative normalized adic valuations, with log equal to minus ord. -/
theorem rationalPlace_log {p : ℕ} (hp : p.Prime) {q : ℚ} (qn : q≠0) :
    WithZero.log ((rationalPlace p hp).valuation ℚ q) = -padicValRat p q := by
  let _ : Fact p.Prime := ⟨hp⟩
  let v := rationalPlace p hp
  let V := v.valuation ℚ
  have atPrime (t : ℕ) (ht : t.Prime) : WithZero.log (V (t:ℚ))= -padicValRat p t := by
    have transfer : V (t:ℚ)=v.intValuation (t:𝓞 ℚ) := by
      simpa only [map_natCast] using v.valuation_of_algebraMap (K:=ℚ) (t:𝓞 ℚ)
    rw [transfer]
    by_cases E : t=p
    · subst t
      rw [v.intValuation_singleton (by exact_mod_cast hp.ne_zero) rfl,WithZero.log_exp,padicValRat.self hp.one_lt]
    · have h := (HeightOneSpectrum.intValuation_eq_one_iff).mpr (show (t:𝓞 ℚ)∉v.asIdeal by
        rw [mem_rationalPlace, Nat.prime_dvd_prime_iff_eq hp ht]; exact Ne.symm E)
      rw [h,WithZero.log_one,padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd
        (by rwa [Nat.prime_dvd_prime_iff_eq hp ht,eq_comm])]
      simp
  have natVal (n : ℕ) : n≠0 → WithZero.log (V (n:ℚ))= -padicValRat p n := by
    induction n using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul t n ht ih =>
      intro tn
      have t0 : (t:ℚ)≠0 := by exact_mod_cast ht.ne_zero
      have n0 : n≠0 := right_ne_zero_of_mul tn
      have nq : (n:ℚ)≠0 := by exact_mod_cast n0
      rw [Nat.cast_mul,map_mul,WithZero.log_mul ((map_ne_zero V).mpr t0) ((map_ne_zero V).mpr nq),
        atPrime t ht,ih n0,padicValRat.mul t0 nq,neg_add]
  have intVal (z : ℤ) (z0 : z≠0) : WithZero.log (V (z:ℚ))= -padicValRat p z := by
    cases z with
    | ofNat t => exact natVal t (by simpa using z0)
    | negSucc t =>
      simp only [Int.cast_negSucc,←Nat.cast_succ,Valuation.map_neg,padicValRat.neg]
      exact natVal _ (Nat.succ_ne_zero _)
  have nn : (q.num:ℚ)≠0 := by exact_mod_cast Rat.num_ne_zero.mpr qn
  have dn : (q.den:ℚ)≠0 := by exact_mod_cast q.den_ne_zero
  change WithZero.log (V q)=_
  nth_rw 1 [←q.num_div_den]
  rw [map_div₀, WithZero.log_div ((map_ne_zero V).mpr nn) ((map_ne_zero V).mpr dn),
    intVal q.num (Rat.num_ne_zero.mpr qn),natVal _ q.den_ne_zero]
  have E := padicValRat.div (p:=p) nn dn
  rw [q.num_div_den] at E
  omega

theorem even_off_support {c : Additive (SquareClasses ℚ)} (good : UnramifiedAtGoodPlaces c)
    {q : ℚ} (qn : q≠0) (h : Additive.ofMul (squareClass q qn)=c)
    {p : ℕ} (hp : p.Prime) (outside : ∀ i, primes i≠p) : Even (padicValRat p q) := by
  have e := even_good_valuation good (rationalPlace p hp) (good_rationalPlace hp outside) qn h
  rwa [rationalPlace_log hp qn,even_neg] at e

theorem square_of_positive_even {q : ℚ} (hq : 0<q)
    (even : ∀ p : ℕ, p.Prime → Even (padicValRat p q)) : IsSquare q := by
  obtain ⟨d,r,sf,E⟩ := MagicSquareEdgeDescent.squarefree_rep hq
  have dn : (d:ℚ)≠0 := by exact_mod_cast sf.ne_zero
  have rn : r≠0 := by intro z; simp [z] at E; linarith
  by_cases one : d=1
  · exact (isSquare_iff_exists_sq _).mpr ⟨r,by simpa [one] using E⟩
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd one
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨k,hk⟩ := even p hp
  rw [E,padicValRat.mul dn (pow_ne_zero 2 rn),padicValRat.pow,padicValRat.of_nat,
    ←Nat.factorization_def _ hp,Nat.factorization_eq_one_of_squarefree sf hp pd] at hk
  omega

#print axioms even_off_support
#print axioms square_of_positive_even
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImageRational
