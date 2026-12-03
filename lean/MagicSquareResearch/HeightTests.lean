import MagicSquareResearch.Balance
import MagicSquareResearch.ResidueBranches

/-! Two tests of approaches to a global bound on center height. -/

namespace MagicSquareCenter

/-- Scaling all square roots by a positive integer preserves the exact
nine-entry and eight-line problem and multiplies the center root by it. -/
theorem admissible_scale {e : ℕ} (H : AdmissibleCenter e) {t : ℕ} (ht : 0 < t) :
    AdmissibleCenter (t*e) := by
  obtain ⟨a,b,he,hinj,hsq⟩ := H
  let k := (t : ℤ)^2
  have K : 0 < k := by dsimp [k]; positivity
  have cells (i j : Fin 3) :
      grid (((t*e : ℕ) : ℤ)^2) (k*a) (k*b) i j = k*grid ((e : ℤ)^2) a b i j := by
    fin_cases i <;> fin_cases j <;> simp [grid,k] <;> ring
  refine ⟨k*a,k*b,Nat.mul_pos ht he,?_,?_⟩
  · intro i j l m hh
    simp only [cells] at hh
    exact hinj (mul_left_cancel₀ K.ne' hh)
  · intro i j
    rw [cells]
    obtain ⟨hp,x,hx⟩ := hsq i j
    refine ⟨mul_pos K hp,t*x,?_⟩
    rw [hx]; simp [k,mul_pow]

theorem unbounded_admissible_of_official (H : type_of% @MagicSquares.exists_magic_square_squares)
    (B : ℕ) : ∃ e > B, AdmissibleCenter e := by
  obtain ⟨e,a,b,he,hinj,hsq⟩ := official_iff_centered.mp H
  refine ⟨(B+1)*e,?_,admissible_scale ⟨a,b,he,hinj,hsq⟩ (by omega)⟩
  have := Nat.mul_le_mul_left (B+1) he
  simpa using Nat.lt_of_lt_of_le (Nat.lt_succ_self B) (by simpa using this)

/-- The known prime-power balance and splitting conditions, even strengthened
to strict nondominance for every block and 1 mod 8 for every prime, leave
arbitrarily large center roots. This asserts only these arithmetic filters. -/
theorem unbounded_roots_passing_balance (B : ℕ) :
    ∃ e > B, Odd e ∧ (∀ p : ℕ, p.Prime → p ∣ e → p % 8 = 1) ∧
      ∀ p s h : ℕ, p.Prime → 0 < s → e = p^s*h → p^s < h := by
  let n := B+1
  let e := (17*41*73)^n
  have npos : 0 < n := by omega
  have primes {p : ℕ} (hp : p.Prime) (hd : p ∣ e) : p=17 ∨ p=41 ∨ p=73 := by
    have d : p ∣ 17*41*73 := hp.dvd_of_dvd_pow hd
    rcases hp.dvd_mul.mp d with d|d
    · rcases hp.dvd_mul.mp d with d|d
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 17)).mp d)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41)).mp d))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 73)).mp d))
  refine ⟨e,?_,?_,?_,?_⟩
  · have hh : B < 2^n := lt_trans (by omega : B < n) (Nat.lt_two_pow_self)
    exact lt_of_lt_of_le hh (Nat.pow_le_pow_left (by decide : 2 ≤ 17*41*73) n)
  · exact (by decide : Odd (17*41*73 : ℕ)).pow
  · intro p hp hd
    rcases primes hp hd with rfl|rfl|rfl <;> decide
  · intro p s h hp hs fac
    have hd : p ∣ e := fac ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega : s ≠ 0)) _
    have bound (q : ℕ) (hne : ¬p ∣ q) (hl : p < q) (eq : e = p^n*q^n) : p^s < h := by
      have hh : p^s ∣ p^n*q^n := eq ▸ fac ▸ dvd_mul_right _ _
      have pp : Prime p := Nat.prime_iff.mp hp
      have div : p^s ∣ p^n := pp.pow_dvd_of_dvd_mul_right s (fun h => hne (hp.dvd_of_dvd_pow h)) hh
      have le := Nat.le_of_dvd (pow_pos hp.pos _) div
      have lt : p^n < q^n := Nat.pow_lt_pow_left hl (by omega)
      by_contra! hle
      have neq := Nat.mul_le_mul le (le_trans hle le)
      have strict : p^n*p^n < p^n*q^n := Nat.mul_lt_mul_of_pos_left lt (pow_pos hp.pos _)
      omega
    rcases primes hp hd with rfl|rfl|rfl
    · apply bound (41*73) (by decide) (by decide)
      dsimp [e]; rw [← mul_pow]; norm_num
    · apply bound (17*73) (by decide) (by decide)
      dsimp [e]; rw [← mul_pow]; norm_num
    · apply bound (17*41) (by decide) (by decide)
      dsimp [e]; rw [← mul_pow]; norm_num

#print axioms admissible_scale
#print axioms unbounded_admissible_of_official
#print axioms unbounded_roots_passing_balance

end MagicSquareCenter
