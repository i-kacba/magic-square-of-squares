import Mathlib

/-! Verification for the prime factor lists in the boundary sieve. -/
namespace ThreePrimeResidual.EFERungeBD

theorem mem_of_prime_dvd_product {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (pr : ∀ q ∈ L, q.Prime) (h : p ∣ L.prod) : p ∈ L := by
  induction L with
  | nil => exact (hp.ne_one (Nat.dvd_one.mp h)).elim
  | cons q qs ih =>
      rw [List.prod_cons] at h
      rcases hp.dvd_mul.mp h with h | h
      · exact List.mem_cons.mpr (Or.inl
          (((Nat.dvd_prime (pr q (by simp))).mp h).resolve_left hp.ne_one))
      · exact List.mem_cons.mpr (Or.inr (ih (fun u hu => pr u (by simp [hu])) h))

theorem repeated_of_prime_square_dvd_product {p : ℕ} (hp : p.Prime) (L : List ℕ)
    (pr : ∀ q ∈ L, q.Prime) (h : p^2 ∣ L.prod) : 2 ≤ L.count p := by
  induction L with
  | nil =>
      have h' : p ∣ 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h
      exact (hp.ne_one (Nat.dvd_one.mp h')).elim
  | cons q qs ih =>
      have t (u : ℕ) (hu : u ∈ qs) : u.Prime := pr u (by simp [hu])
      rw [List.prod_cons] at h
      by_cases e : q = p
      · subst q
        have h' : p ∣ qs.prod := Nat.dvd_of_mul_dvd_mul_left hp.pos (by simpa [pow_two] using h)
        have H := List.count_pos_iff.mpr (mem_of_prime_dvd_product hp qs t h')
        simp only [List.count_cons_self]
        omega
      · have np : ¬ p ∣ q := fun H => e (((Nat.dvd_prime (pr q (by simp))).mp H).resolve_left hp.ne_one).symm
        have co := hp.coprime_iff_not_dvd.mpr np
        have H := ih t ((co.pow_left 2).dvd_of_dvd_mul_left h)
        simpa only [List.count_cons_of_ne e] using H

theorem reject_square {p : ℕ} (hp : p.Prime) (pm : p%4=1) {n : ℤ} (L : List ℕ)
    (factors : L.prod = n.natAbs) (pr : ∀ q ∈ L, q.Prime)
    (sq : ∀ q ∈ L, q%4=1 → L.count q ≤ 1) (h : (p : ℤ)^2 ∣ n) : False := by
  have e : p^2 ∣ L.prod := by simpa [factors, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h
  have r := repeated_of_prime_square_dvd_product hp L pr e
  have m : p ∈ L := List.count_pos_iff.mp (by omega)
  have H := sq p m pm
  omega

#print axioms reject_square

end ThreePrimeResidual.EFERungeBD
