import MagicSquareResearch.OffsetUnits

/-! Classification of a normalized opposite pair with {2,3}-smooth numerator. -/

namespace MagicSquareSmoothOffset

open MagicSquareOffsetUnits

/-- Every prime divisor of `n` is 2 or 3. -/
def Smooth23 (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3

private theorem common_prime_false {m n p : ℕ} (cop : m.Coprime n) (hp : p.Prime)
    (hm : p ∣ m) (hn : p ∣ n) : False :=
  hp.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd hm hn)

private theorem odd_sum_no_cancel {m n p : ℕ} (cop : m.Coprime n)
    (hp : p.Prime) (ho : p ≠ 2) (hs : p ∣ n+m) : ¬ p ∣ n^2+m^2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro h
  have hsum : (n : ZMod p) + (m : ZMod p) = 0 := by
    simpa only [Nat.cast_add] using (ZMod.natCast_eq_zero_iff (n+m) p).mpr hs
  have hn : (n : ZMod p) = -(m : ZMod p) := by linear_combination hsum
  have hsq : (n : ZMod p)^2 + (m : ZMod p)^2 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow] using (ZMod.natCast_eq_zero_iff (n^2+m^2) p).mpr h
  rw [hn, neg_sq] at hsq
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact ((Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp hz)).elim hp.ne_one ho
  have hzero : (2 : ZMod p) * (m : ZMod p)^2 = 0 := by linear_combination hsq
  have hm : (m : ZMod p) = 0 := by simpa using (mul_eq_zero.mp hzero).resolve_left htwo
  have hn' : (n : ZMod p) = 0 := by simp [hn, hm]
  exact common_prime_false cop hp ((ZMod.natCast_eq_zero_iff m p).mp hm)
    ((ZMod.natCast_eq_zero_iff n p).mp hn')

/-- An odd prime in the sum of the reduced half-angle parameters survives
reduction of the normalized offset. -/
theorem sum_prime_dvd_offset_num {p m n : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hmn : m < n) (cop : m.Coprime n) (hs : p ∣ n+m) :
    p ∣ (offsetParam ((m : ℚ)/n)).num.natAbs := by
  let P := 4*m*n*(n-m)*(n+m)
  let T := (n^2+m^2)^2
  let w := offsetParam ((m : ℚ)/n)
  have hn : 0 < n := by omega
  have hT : 0 < T := by dsimp [T]; positivity
  have hraw : w.num * (T : ℤ) = (P : ℤ) * (w.den : ℤ) := by
    have eq : (w.num : ℚ)/w.den = (P : ℚ)/T := w.num_div_den.trans (offset_fraction hmn)
    exact_mod_cast (div_eq_div_iff (by exact_mod_cast w.den_nz)
      (by exact_mod_cast hT.ne')).mp eq
  have hpP : p ∣ P := dvd_mul_of_dvd_right hs _
  have hpd := (Int.natCast_dvd.mpr hpP).trans (dvd_mul_right (P : ℤ) (w.den : ℤ))
  rw [← hraw] at hpd
  have hnum : (p : ℤ) ∣ w.num := ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpd).resolve_right (by
    intro h
    exact odd_sum_no_cancel cop hp ho hs (hp.dvd_of_dvd_pow (Int.natCast_dvd.mp h)))
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hnum

private theorem sole_prime_dvd {n p : ℕ} (hn : n ≠ 1)
    (only : ∀ q : ℕ, q.Prime → q ∣ n → q = p) : p ∣ n := by
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hn
  rwa [only q hq hd] at hd

private theorem eq_one_of_exclusions {n : ℕ} (hs : Smooth23 n)
    (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) : n = 1 := by
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  rcases hs p hp hd with rfl | rfl
  · exact h2 hd
  · exact h3 hd

private theorem four_dvd_of_only_two {n : ℕ} (hn : 2 < n)
    (only : ∀ p : ℕ, p.Prime → p ∣ n → p = 2) : 4 ∣ n := by
  obtain ⟨k, rfl⟩ := sole_prime_dvd (by omega : n ≠ 1) only
  have hk : 2 ∣ k := sole_prime_dvd (by omega) (fun p hp hd =>
    only p hp (dvd_mul_of_dvd_right hd _))
  obtain ⟨j, rfl⟩ := hk
  exact ⟨j, by ring⟩

/-- The two parity branches of the smooth parameter classification. -/
theorem smooth_parameter_cases {m n : ℕ} (hm : 0 < m) (hmn : m < n) (cop : m.Coprime n)
    (sm : Smooth23 m) (sn : Smooth23 n) (sd : Smooth23 (n-m)) (ss : Smooth23 (n+m)) :
    (m = 1 ∧ n = 2) ∨ (m = 1 ∧ n = 3) := by
  by_cases parity : m % 2 = n % 2
  · right
    have hm2 : ¬ 2 ∣ m := by
      intro h
      have h' : 2 ∣ n := by rw [Nat.dvd_iff_mod_eq_zero] at h ⊢; omega
      exact common_prime_false cop Nat.prime_two h h'
    have hn2 : ¬ 2 ∣ n := by rw [Nat.dvd_iff_mod_eq_zero] at hm2 ⊢; omega
    have hn3 : 3 ∣ n := sole_prime_dvd (by omega) (fun p hp hd =>
      (sn p hp hd).resolve_left (fun h => hn2 (h ▸ hd)))
    have hmo : m = 1 := eq_one_of_exclusions sm hm2 (fun h =>
      common_prime_false cop Nat.prime_three h hn3)
    subst m
    refine ⟨rfl, ?_⟩
    by_contra h
    have hgt : 2 < n-1 := by rw [Nat.dvd_iff_mod_eq_zero] at hn2; omega
    have hd3 : ¬ 3 ∣ n-1 := by rw [Nat.dvd_iff_mod_eq_zero] at hn3 ⊢; omega
    have hs3 : ¬ 3 ∣ n+1 := by rw [Nat.dvd_iff_mod_eq_zero] at hn3 ⊢; omega
    have hd4 : 4 ∣ n-1 := four_dvd_of_only_two hgt (fun p hp hd =>
      (sd p hp hd).resolve_right (fun h => hd3 (h ▸ hd)))
    have hs4 : 4 ∣ n+1 := four_dvd_of_only_two (by omega) (fun p hp hd =>
      (ss p hp hd).resolve_right (fun h => hs3 (h ▸ hd)))
    rw [Nat.dvd_iff_mod_eq_zero] at hd4 hs4
    omega
  · left
    have hs2 : ¬ 2 ∣ n+m := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hd2 : ¬ 2 ∣ n-m := by rw [Nat.dvd_iff_mod_eq_zero]; omega
    have hs3 : 3 ∣ n+m := sole_prime_dvd (by omega) (fun p hp hd =>
      (ss p hp hd).resolve_left (fun h => hs2 (h ▸ hd)))
    have hm3 : ¬ 3 ∣ m := by
      intro h
      have h' : 3 ∣ n := by rw [Nat.dvd_iff_mod_eq_zero] at hs3 h ⊢; omega
      exact common_prime_false cop Nat.prime_three h h'
    have hn3 : ¬ 3 ∣ n := by
      intro h
      apply hm3
      rw [Nat.dvd_iff_mod_eq_zero] at hs3 h ⊢
      omega
    have hd3 : ¬ 3 ∣ n-m := by
      intro h
      apply hm3
      rw [Nat.dvd_iff_mod_eq_zero] at hs3 h ⊢
      omega
    have hgap : n-m = 1 := eq_one_of_exclusions sd hd2 hd3
    have hm2 : ¬ 2 ∣ m := by
      intro h
      have h' : ¬ 2 ∣ n := by rw [Nat.dvd_iff_mod_eq_zero] at h ⊢; omega
      have hn1 := eq_one_of_exclusions sn h' hn3
      omega
    have hmo := eq_one_of_exclusions sm hm2 hm3
    exact ⟨hmo, by omega⟩

/-- The unique normalized opposite pair whose reduced offset numerator has
prime factors only 2 and 3. -/
theorem smooth_offset_eq {w : ℚ} (hw0 : 0 < w) (hw1 : w < 1)
    (hplus : IsSquare (1+w)) (hminus : IsSquare (1-w))
    (hs : Smooth23 w.num.natAbs) : w = 24/25 := by
  obtain ⟨x, hx⟩ := hplus.exists_sq
  obtain ⟨y, hy⟩ := hminus.exists_sq
  have hx' : |x|^2 = 1+w := by rw [sq_abs, ← hx]
  have hy' : |y|^2 = 1-w := by rw [sq_abs, ← hy]
  have hy0 : 0 < |y| := by
    refine lt_of_le_of_ne (abs_nonneg _) ?_
    intro h
    rw [← h] at hy'
    linarith
  have hyx : |y| < |x| := by
    by_contra! h
    have hsq := pow_le_pow_left₀ (abs_nonneg x) h 2
    rw [hx', hy'] at hsq
    linarith
  obtain ⟨m, n, hm, hmn, cop, hw, keep⟩ := reduced_pair_parameter hy0 hyx hx' hy'
  have hs₁ (p : ℕ) (hp : p.Prime) (hd : p ∣ m*n*(n-m)) : p = 2 ∨ p = 3 := by
    by_cases h : p = 2
    · exact Or.inl h
    · exact hs p hp (keep p hp h hd)
  have sm : Smooth23 m := fun p hp hd => hs₁ p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  have sn : Smooth23 n := fun p hp hd => hs₁ p hp (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _)
  have sd : Smooth23 (n-m) := fun p hp hd => hs₁ p hp (dvd_mul_of_dvd_right hd _)
  have ss : Smooth23 (n+m) := by
    intro p hp hd
    by_cases h : p = 2
    · exact Or.inl h
    · apply hs p hp
      rw [hw]
      exact sum_prime_dvd_offset_num hp h hmn cop hd
  rcases smooth_parameter_cases hm hmn cop sm sn sd ss with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [offsetParam] at hw <;> exact hw

/-- The value `24/25` is realized by the rational roots `7/5` and `1/5`. -/
theorem smooth_offset_sharp :
    0 < (24/25 : ℚ) ∧ (24/25 : ℚ) < 1 ∧
    IsSquare (1+(24/25 : ℚ)) ∧ IsSquare (1-(24/25 : ℚ)) ∧
    Smooth23 (24/25 : ℚ).num.natAbs := by
  refine ⟨by norm_num, by norm_num, ⟨7/5, by norm_num⟩, ⟨1/5, by norm_num⟩, ?_⟩
  have hnum : (24/25 : ℚ).num.natAbs = 24 := by
    have h : (((24 : ℤ) : ℚ) / ((25 : ℤ) : ℚ)).num = 24 :=
      @Rat.num_div_eq_of_coprime 24 25 (by decide) (by decide)
    have eq : (((24 : ℤ) : ℚ) / ((25 : ℤ) : ℚ)) = (24/25 : ℚ) := by norm_num
    rw [eq] at h
    exact congrArg Int.natAbs h
  rw [hnum]
  intro p hp hd
  have hd' : p ∣ 2^3*3 := by exact hd
  rcases hp.dvd_mul.mp hd' with h | h
  · exact Or.inl (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
  · exact Or.inr (((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hp.ne_one)

/-- For pairwise distinct normalized offsets, two admissible smooth pairs
have the same index. -/
theorem smooth_pair_unique_index {ι : Type*} {w : ι → ℚ} (inj : Function.Injective w)
    {i j : ι}
    (hi : 0 < w i ∧ w i < 1 ∧ IsSquare (1+w i) ∧ IsSquare (1-w i) ∧ Smooth23 (w i).num.natAbs)
    (hj : 0 < w j ∧ w j < 1 ∧ IsSquare (1+w j) ∧ IsSquare (1-w j) ∧ Smooth23 (w j).num.natAbs) :
    i = j := by
  obtain ⟨hi0, hi1, hip, him, his⟩ := hi
  obtain ⟨hj0, hj1, hjp, hjm, hjs⟩ := hj
  exact inj ((smooth_offset_eq hi0 hi1 hip him his).trans (smooth_offset_eq hj0 hj1 hjp hjm hjs).symm)

#print axioms sum_prime_dvd_offset_num
#print axioms smooth_parameter_cases
#print axioms smooth_offset_eq
#print axioms smooth_offset_sharp
#print axioms smooth_pair_unique_index

end MagicSquareSmoothOffset
