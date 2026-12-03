import Mathlib

/-! Arithmetic of the normalized congruent-number duplication formula.
Here A and B are the absolute numerator and positive denominator of x/n. -/

namespace AxisRankDuplication

def gap (A B : ℕ) : ℕ := ((A : ℤ)^2 - (B : ℤ)^2).natAbs

def area (A B : ℕ) : ℕ := A * B * gap A B

def numerator (A B : ℕ) : ℕ := (A^2 + B^2)^2

def denominator (A B : ℕ) : ℕ := 4 * area A B

def cancellation (A B : ℕ) : ℕ := if Odd A ∧ Odd B then 2 else 1

def kappa (n : ℕ) : ℕ := if Odd n then 16 else 4

def duplicate (z : ℕ × ℕ) : ℕ × ℕ :=
  (numerator z.1 z.2 / (cancellation z.1 z.2)^2,
   denominator z.1 z.2 / (cancellation z.1 z.2)^2)

theorem cancellation_pos (A B : ℕ) : 0 < cancellation A B := by
  unfold cancellation
  split <;> decide

theorem area_eq_natAbs (A : ℤ) (B : ℕ) :
    area A.natAbs B = (A * (B : ℤ) * (A^2 - (B : ℤ)^2)).natAbs := by
  unfold area gap
  simp only [Int.natAbs_mul, Int.natAbs_natCast]
  rw [Int.natAbs_pow_two]

private theorem gap_of_le {A B : ℕ} (h : B ≤ A) : gap A B = A^2 - B^2 := by
  unfold gap
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_sub (Nat.pow_le_pow_left h 2),
    Int.natAbs_natCast]

private theorem area_comm (A B : ℕ) : area A B = area B A := by
  unfold area gap
  rw [mul_comm A B, ← Int.natAbs_neg ((A : ℤ)^2 - (B : ℤ)^2)]
  congr 2
  ring

private theorem odd_square_mod_eight {a : ℕ} (h : Odd a) : a^2 % 8 = 1 := by
  rw [Nat.pow_mod]
  have finite : ∀ c : Fin 8, c.val % 2 = 1 → c.val^2 % 8 = 1 := by decide
  apply finite ⟨a % 8, Nat.mod_lt _ (by decide)⟩
  change a % 8 % 2 = 1
  rwa [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8), ← Nat.odd_iff]

private theorem half_sum_odd {A B : ℕ} (ha : Odd A) (hb : Odd B) :
    let u := (A^2 + B^2) / 2
    A^2 + B^2 = 2 * u ∧ Odd u := by
  have a8 := odd_square_mod_eight ha
  have b8 := odd_square_mod_eight hb
  dsimp only
  constructor
  · omega
  · exact Nat.odd_iff.mpr (by omega)

private theorem area_eight_dvd {A B : ℕ} (ha : Odd A) (hb : Odd B) : 8 ∣ area A B := by
  have a8 : (A : ℤ)^2 % 8 = 1 := by exact_mod_cast odd_square_mod_eight ha
  have b8 : (B : ℤ)^2 % 8 = 1 := by exact_mod_cast odd_square_mod_eight hb
  have div : (8 : ℤ) ∣ (A : ℤ)^2 - (B : ℤ)^2 := by omega
  have dv : 8 ∣ gap A B := by
    unfold gap
    exact_mod_cast Int.dvd_natAbs.mpr div
  exact dvd_mul_of_dvd_right dv _

private theorem area_even (A B : ℕ) : 2 ∣ area A B := by
  by_cases ha : Odd A
  · by_cases hb : Odd B
    · exact (by decide : 2 ∣ 8).trans (area_eight_dvd ha hb)
    · rw [Nat.odd_iff] at hb
      have hB : 2 ∣ B := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hB A) _
  · rw [Nat.odd_iff] at ha
    have hA : 2 ∣ A := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hA B) _

private theorem sum_odd_of_not_both_odd {A B : ℕ} (co : A.Coprime B)
    (h : ¬ (Odd A ∧ Odd B)) : Odd (A^2+B^2) := by
  have not_even : ¬ (2 ∣ A ∧ 2 ∣ B) := by
    rintro ⟨ha, hb⟩
    exact Nat.prime_two.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd ha hb)
  have square_mod_two (t : ℕ) : t^2 % 2 = t % 2 := by
    rw [Nat.pow_mod]
    have finite : ∀ i : Fin 2, i.val^2 % 2 = i.val := by decide
    exact finite ⟨t % 2, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.odd_iff] at h
  simp only [Nat.dvd_iff_mod_eq_zero] at not_even
  rw [Nat.odd_iff, Nat.add_mod, square_mod_two, square_mod_two]
  omega

private theorem no_odd_common_prime {A B p : ℕ} (co : A.Coprime B)
    (hp : p.Prime) (p2 : p ≠ 2) (hs : p ∣ A^2 + B^2) (hd : p ∣ denominator A B) : False := by
  have ht : ¬ p ∣ 2 := fun h =>
    ((Nat.dvd_prime Nat.prime_two).mp h).elim hp.ne_one p2
  have n4 : ¬ p ∣ 4 := fun h => ht (hp.dvd_of_dvd_pow (by simpa using h : p ∣ 2^2))
  have da (h : p ∣ A) : False := by
    have H : p ∣ B^2 := (Nat.dvd_add_iff_right (dvd_pow h (by decide : 2 ≠ 0))).mpr hs
    exact hp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd h (hp.dvd_of_dvd_pow H))
  have db (h : p ∣ B) : False := by
    have H : p ∣ A^2 := (Nat.dvd_add_iff_left (dvd_pow h (by decide : 2 ≠ 0))).mpr hs
    exact hp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow H) h)
  have hq : p ∣ A * B * gap A B := (hp.dvd_mul.mp hd).resolve_left n4
  rcases hp.dvd_mul.mp hq with hab | hgap
  · exact (hp.dvd_mul.mp hab).elim da db
  · apply da
    have hsum : (p : ℤ) ∣ (A : ℤ)^2 + (B : ℤ)^2 := by exact_mod_cast hs
    have hsub : (p : ℤ) ∣ (A : ℤ)^2 - (B : ℤ)^2 := by
      apply Int.dvd_natAbs.mp
      unfold gap at hgap
      exact_mod_cast hgap
    have hx : (p : ℤ) ∣ 2 * (A : ℤ)^2 := by
      rw [show 2 * (A : ℤ)^2 =
        ((A : ℤ)^2 + (B : ℤ)^2) + ((A : ℤ)^2 - (B : ℤ)^2) by ring]
      exact dvd_add hsum hsub
    have hn : p ∣ 2 * A^2 := by exact_mod_cast hx
    exact hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hn).resolve_left ht)

/-- Exact cancellation in the reduced abscissa of a doubled point. -/
theorem duplication_gcd {A B : ℕ} (co : A.Coprime B) :
    (numerator A B).gcd (denominator A B) = (cancellation A B)^2 := by
  by_cases both : Odd A ∧ Odd B
  · let u := (A^2+B^2)/2
    obtain ⟨hs, hu⟩ := half_sum_odd both.1 both.2
    have ns : numerator A B = 4 * u^2 := by
      unfold numerator
      rw [hs, mul_pow]
      rfl
    have co' : (u^2).Coprime (area A B) := by
      apply Nat.coprime_of_dvd'
      intro p pp pu pq
      exfalso
      have p2 : p ≠ 2 := by
        rintro rfl
        have z : 2 ∣ u := pp.dvd_of_dvd_pow pu
        have h1 := Nat.odd_iff.mp hu
        have h0 := Nat.mod_eq_zero_of_dvd z
        omega
      apply no_odd_common_prime co pp p2
      · rw [hs]
        exact dvd_mul_of_dvd_right (pp.dvd_of_dvd_pow pu) 2
      · exact dvd_mul_of_dvd_right pq 4
    rw [ns, denominator, Nat.gcd_mul_left, co'.gcd_eq_one, cancellation, if_pos both]
    decide
  · simp only [cancellation, if_neg both, one_pow, ← Nat.coprime_iff_gcd_eq_one]
    apply Nat.coprime_of_dvd'
    intro p pp pn pd
    exfalso
    have hs : p ∣ A^2+B^2 := pp.dvd_of_dvd_pow pn
    have p2 : p ≠ 2 := by
      rintro rfl
      have h1 := Nat.odd_iff.mp (sum_odd_of_not_both_odd co both)
      have h0 := Nat.mod_eq_zero_of_dvd hs
      omega
    exact no_odd_common_prime co pp p2 hs pd

/-- After reduction, the numerator is odd and the denominator is even. -/
theorem duplicate_parity {A B : ℕ} (co : A.Coprime B) :
    Odd (duplicate (A,B)).1 ∧ Even (duplicate (A,B)).2 := by
  by_cases both : Odd A ∧ Odd B
  · let u := (A^2+B^2)/2
    obtain ⟨hs, hu⟩ := half_sum_odd both.1 both.2
    have ns : numerator A B = 4 * u^2 := by
      unfold numerator
      rw [hs, mul_pow]
      rfl
    change Odd (numerator A B / (cancellation A B)^2) ∧
      Even (denominator A B / (cancellation A B)^2)
    rw [ns, denominator, cancellation, if_pos both]
    norm_num
    exact ⟨hu.pow, even_iff_two_dvd.mpr (area_even A B)⟩
  · simp only [duplicate, cancellation, if_neg both, one_pow, Nat.div_one]
    exact ⟨(sum_odd_of_not_both_odd co both).pow,
      even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)⟩

private theorem denominator_le_numerator_of_le {A B : ℕ} (h : B ≤ A) :
    denominator A B ≤ numerator A B := by
  unfold denominator area numerator
  rw [gap_of_le h]
  have H := sq_nonneg ((A : ℤ)^2 - 2 * (A : ℤ) * (B : ℤ) - (B : ℤ)^2)
  have sub : ((A^2 - B^2 : ℕ) : ℤ) = (A : ℤ)^2 - (B : ℤ)^2 := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left h 2), Nat.cast_pow, Nat.cast_pow]
  have E : 4 * ((A : ℤ) * (B : ℤ) * ((A^2 - B^2 : ℕ) : ℤ)) ≤ ((A : ℤ)^2 + (B : ℤ)^2)^2 := by
    rw [sub]
    nlinarith only [H]
  exact_mod_cast E

theorem denominator_le_numerator (A B : ℕ) : denominator A B ≤ numerator A B := by
  rcases le_total B A with h | h
  · exact denominator_le_numerator_of_le h
  · simpa only [denominator, area_comm B A, numerator, add_comm (B^2) (A^2)]
      using denominator_le_numerator_of_le h

/-- The factor 2 can be extracted from the square part when both
input coordinates are odd. Odd n leaves one more factor 2 in s. -/
theorem cancellation_dvd_squarepart {A B n s : ℕ} (sf : Squarefree n) (eq : area A B = n * s^2) :
    cancellation A B ∣ s ∧ (Odd n → 2 * cancellation A B ∣ s) := by
  have evenS (not_even_n : ¬ 2 ∣ n) : 2 ∣ s :=
    Nat.prime_two.dvd_of_dvd_pow
      ((Nat.prime_two.dvd_mul.mp (eq ▸ area_even A B)).resolve_left not_even_n)
  by_cases both : Odd A ∧ Odd B
  · rw [cancellation, if_pos both]
    have h8 : 8 ∣ n * s^2 := eq ▸ area_eight_dvd both.1 both.2
    have s2 : 2 ∣ s := by
      by_contra hn
      rw [Nat.dvd_iff_mod_eq_zero] at hn
      have hs : Odd s := Nat.odd_iff.mpr (by omega)
      have hs8 := odd_square_mod_eight hs
      have h := Nat.mod_eq_zero_of_dvd h8
      rw [Nat.mul_mod, hs8] at h
      have n8 : 8 ∣ n := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
      exact (Nat.squarefree_iff_prime_squarefree.mp sf 2 Nat.prime_two)
        ((by decide : 2 * 2 ∣ 8).trans n8)
    refine ⟨s2, fun od => ?_⟩
    have co : (8 : ℕ).Coprime n := by
      change (2^3 : ℕ).Coprime n
      exact od.coprime_two_right.symm.pow_left _
    have hs8 := co.dvd_of_dvd_mul_left h8
    obtain ⟨u, rfl⟩ := s2
    have h2u : 2 ∣ u := by
      apply Nat.prime_two.dvd_of_dvd_pow (n := 2)
      have M : 4 * 2 ∣ 4 * u^2 := by simpa [mul_pow] using hs8
      exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) M
    obtain ⟨v, hv⟩ := h2u
    exact ⟨v, by rw [hv]; ring⟩
  · rw [cancellation, if_neg both, mul_one]
    refine ⟨one_dvd _, fun od => evenS ?_⟩
    intro hd
    have h0 := Nat.mod_eq_zero_of_dvd hd
    have h1 := Nat.odd_iff.mp od
    omega

/-- Lower bound on the unreduced numerator, with its exact cancellation factor. -/
theorem numerator_lower {A B n s : ℕ} (sf : Squarefree n)
    (hs : 0 < s) (eq : area A B = n * s^2) :
    (cancellation A B)^2 * kappa n * n ≤ numerator A B := by
  obtain ⟨gdiv, boost⟩ := cancellation_dvd_squarepart sf eq
  have D := denominator_le_numerator A B
  rw [denominator, eq] at D
  by_cases hn : Odd n
  · have le := Nat.le_of_dvd hs (boost hn)
    calc
      _ = 4 * n * (2 * cancellation A B)^2 := by rw [kappa, if_pos hn]; ring
      _ ≤ 4 * n * s^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)
      _ ≤ _ := by simpa only [mul_assoc] using D
  · have le := Nat.le_of_dvd hs gdiv
    calc
      _ = 4 * n * (cancellation A B)^2 := by rw [kappa, if_neg hn]; ring
      _ ≤ 4 * n * s^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2)
      _ ≤ _ := by simpa only [mul_assoc] using D

/-- On the positive branch the sum before cancellation is bounded by the
fourth power of the input sum. -/
theorem numerator_add_denominator_le {A B : ℕ} (h : B ≤ A) :
    numerator A B + denominator A B ≤ (A+B)^4 := by
  unfold numerator denominator area
  rw [gap_of_le h]
  have D : ((A^2 - B^2 : ℕ) : ℤ) = (A : ℤ)^2 - (B : ℤ)^2 := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left h 2), Nat.cast_pow, Nat.cast_pow]
  have E : ((A : ℤ)^2 + (B : ℤ)^2)^2 +
      4 * ((A : ℤ) * (B : ℤ) * ((A^2 - B^2 : ℕ) : ℤ)) ≤ ((A : ℤ) + (B : ℤ))^4 := by
    rw [D]
    have H : 0 ≤ 4 * (A : ℤ) * (B : ℤ)^2 * ((A : ℤ) + 2 * (B : ℤ)) := by positivity
    nlinarith only [H]
  exact_mod_cast E

#print axioms duplication_gcd
#print axioms duplicate_parity
#print axioms numerator_lower
#print axioms numerator_add_denominator_le

end AxisRankDuplication
