import MagicSquareResearch.CenterSplitPart
import MagicSquareResearch.TwoPrimeCenterExclusion
import MagicSquareResearch.ThreeBlockBinarySquare

/-! Restrictions on the prime factors of the center root, including imprimitive grids. -/
namespace MagicSquareCenter

theorem not_admissible_p2qr {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p≠q) (pr : p≠r) (qr : q≠r) : ¬ AdmissibleCenter (p^2*q*r) := by
  intro H
  obtain ⟨x,y,_,I,S,P⟩ := admissible_p2qr_requires_primitive_pqr hp hq hr pq pr qr H
  exact ThreePrimeResidual.Physical.Binary.ThreeBlock.squarefree_grid_excluded rfl hp hq hr pq pr qr P I S

theorem not_admissible_prime_power {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ¬ AdmissibleCenter (p^k) := by
  intro H
  obtain ⟨d,D,C⟩ := primitive_divisor H
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp D
  cases i with
  | zero => exact primitive_center_ne_one (by simpa using C)
  | succ i => exact primitive_center_not_prime_power hp (Nat.succ_pos i) C

theorem not_admissible_pow_mul_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (k : ℕ) :
    ¬ AdmissibleCenter (p^k*q) := by
  by_cases eq : p=q
  · subst q
    simpa [pow_succ] using not_admissible_prime_power hp (k+1)
  intro H
  obtain ⟨d,D,C⟩ := primitive_divisor H
  obtain ⟨u,v,U,V,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul D
  obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp U
  rcases (Nat.dvd_prime hq).mp V with rfl|rfl
  · simp only [mul_one] at C
    cases i with
    | zero => exact primitive_center_ne_one (by simpa using C)
    | succ i => exact primitive_center_not_prime_power hp (Nat.succ_pos i) C
  · cases i with
    | zero => exact primitive_center_not_prime_power hq (by decide : 0<1) (by simpa using C)
    | succ i =>
      have B := primitive_two_prime_exponents hp hq eq (Nat.succ_ne_zero i) (by decide : 1≠0)
        (by simpa only [pow_one] using C)
      omega

theorem not_admissible_three_primes {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    ¬ AdmissibleCenter (p*q*r) := by
  by_cases pq : p=q
  · subst q
    simpa [pow_two] using not_admissible_pow_mul_prime hp hr 2
  by_cases pr : p=r
  · subst r
    simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using not_admissible_pow_mul_prime hp hq 2
  by_cases qr : q=r
  · subst r
    simpa [pow_two,mul_comm,mul_left_comm,mul_assoc] using not_admissible_pow_mul_prime hq hp 2
  intro H
  exact not_admissible_p2qr hp hq hr pq pr qr (by
    convert admissible_scale H hp.pos using 1 <;> ring)

theorem split_length_ge_four {e : ℕ} (H : AdmissibleCenter e) : 4 ≤ (splitPrimeFactors e).length := by
  have he : 0 < e := by obtain ⟨_,_,he,_⟩ := H; exact he
  have K := (admissible_iff_split_product he).mp H
  have prime (p : ℕ) (member : p∈splitPrimeFactors e) := Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp member).1
  generalize splitPrimeFactors e = L at K prime ⊢
  rcases L with _ | ⟨a,L⟩
  · exact (not_admissible_prime_power Nat.prime_two 0 (by simpa using K)).elim
  have ha := prime a (by simp)
  rcases L with _ | ⟨b,L⟩
  · exact (not_admissible_prime_power ha 1 (by simpa using K)).elim
  have hb := prime b (by simp)
  rcases L with _ | ⟨c,L⟩
  · exact (not_admissible_pow_mul_prime ha hb 1 (by simpa using K)).elim
  have hc := prime c (by simp)
  rcases L with _ | ⟨d,L⟩
  · exact (not_admissible_three_primes ha hb hc (by simpa [mul_assoc] using K)).elim
  simp

#print axioms not_admissible_p2qr
#print axioms not_admissible_prime_power
#print axioms not_admissible_pow_mul_prime
#print axioms not_admissible_three_primes
#print axioms split_length_ge_four
end MagicSquareCenter
