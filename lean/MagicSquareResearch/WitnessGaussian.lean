import Mathlib

/-!
# Exact Gaussian enumeration of opposite pairs

The norm of the Gaussian integer formed from the product of the opposite
roots and their positive offset is the fourth power of the center root.
The block factorization lemma enumerates all possible Gaussian factors
above each rational prime with coprime remaining norm.
-/

namespace MagicSquares.Witness

local notation "ℤ[i]" => GaussianInt

private def normNat (z : ℤ[i]) : ℕ := z.norm.natAbs

@[simp] private theorem normNat_mul (z w : ℤ[i]) :
    normNat (z * w) = normNat z * normNat w := by
  simp [normNat, Int.natAbs_mul]

@[simp] private theorem normNat_one : normNat (1 : ℤ[i]) = 1 := by
  simp [normNat]

@[simp] private theorem normNat_star (z : ℤ[i]) :
    normNat (star z) = normNat z := by
  simp [normNat]

@[simp] private theorem normNat_pow (z : ℤ[i]) (n : ℕ) :
    normNat (z ^ n) = normNat z ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih]

@[simp] private theorem normNat_natCast (q : ℕ) :
    normNat (q : ℤ[i]) = q * q := by
  simp [normNat, Int.natAbs_mul]

private theorem normNat_unit (u : ℤ[i]ˣ) : normNat (u : ℤ[i]) = 1 :=
  Zsqrtd.norm_eq_one_iff.mpr u.isUnit

private theorem normNat_cast (z : ℤ[i]) :
    (normNat z : ℤ[i]) = z * star z := by
  rw [← Int.cast_natCast]
  change ((z.norm.natAbs : ℤ) : ℤ[i]) = z * star z
  rw [GaussianInt.abs_natCast_norm, Zsqrtd.norm_eq_mul_conj]

private theorem prime_of_normNat_prime {z : ℤ[i]} {p : ℕ}
    (hp : p.Prime) (hz : normNat z = p) : Prime z := by
  apply Irreducible.prime
  refine ⟨?_, ?_⟩
  · intro hu
    exact hp.ne_one (hz.symm.trans (Zsqrtd.norm_eq_one_iff.mpr hu))
  · intro a b hab
    have hprod : normNat a * normNat b = p := by
      simpa only [normNat_mul] using (congrArg normNat hab).symm.trans hz
    have hadvd : normNat a ∣ p := ⟨normNat b, hprod.symm⟩
    rcases (Nat.dvd_prime hp).mp hadvd with ha | ha
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha)
    · rw [ha] at hprod
      have hbn : normNat b = 1 :=
        Nat.eq_of_mul_eq_mul_left hp.pos (hprod.trans (mul_one p).symm)
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hbn)

theorem offset_gaussian_norm {e u v : ℕ} {d : ℤ}
    (hu : (u : ℤ) ^ 2 = (e : ℤ) ^ 2 + d)
    (hv : (v : ℤ) ^ 2 = (e : ℤ) ^ 2 - d) :
    ∃ z : ℤ[i], z.im = d ∧ z.norm.natAbs = e ^ 4 := by
  let z : ℤ[i] := ⟨(u : ℤ) * (v : ℤ), d⟩
  refine ⟨z, rfl, ?_⟩
  have h : z.norm = (e : ℤ) ^ 4 := by
    change (↑u * ↑v : ℤ) * (↑u * ↑v) - (-1) * d * d = (e : ℤ) ^ 4
    calc
      _ = (u : ℤ) ^ 2 * (v : ℤ) ^ 2 + d ^ 2 := by ring
      _ = (e : ℤ) ^ 4 := by rw [hu, hv]; ring
  rw [h]
  simp

/-- Every Gaussian integer of norm `p^n*q` admits one of the `n+1` split
prime assignments, leaving a Gaussian integer of norm `q`. -/
theorem gaussian_prime_block {z π : ℤ[i]} {p q n : ℕ}
    (hp : p.Prime) (hπ : π.norm.natAbs = p)
    (hpq : ¬ p ∣ q) (hz : z.norm.natAbs = p ^ n * q) :
    ∃ i ≤ n, ∃ w : ℤ[i], w.norm.natAbs = q ∧
      z = π ^ i * (star π) ^ (n - i) * w := by
  change normNat π = p at hπ
  change normNat z = p ^ n * q at hz
  have hq : q ≠ 0 := by
    rintro rfl
    exact hpq (dvd_zero _)
  have hprime := prime_of_normNat_prime hp hπ
  have hπbar : normNat (star π) = p := by simpa only [normNat_star] using hπ
  have hprimebar := prime_of_normNat_prime hp hπbar
  have hsplit : (p : ℤ[i]) = π * star π := hπ ▸ normNat_cast π
  have hdvd : z ∣ π ^ n * (star π) ^ n * (q : ℤ[i]) := by
    have h : z ∣ (normNat z : ℤ[i]) := ⟨star z, normNat_cast z⟩
    simpa only [hz, Nat.cast_mul, Nat.cast_pow, hsplit, mul_pow] using h
  obtain ⟨z₁, z₂, hz₁, hz₂, heq⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  obtain ⟨a, b, ha, hb, hz₁eq⟩ := exists_dvd_and_dvd_of_dvd_mul hz₁
  obtain ⟨i, _, hai⟩ := (dvd_prime_pow hprime n).mp ha
  obtain ⟨j, _, hbj⟩ := (dvd_prime_pow hprimebar n).mp hb
  obtain ⟨U, hU⟩ := hai.symm
  obtain ⟨V, hV⟩ := hbj.symm
  let w : ℤ[i] := (U : ℤ[i]) * (V : ℤ[i]) * z₂
  have hw : z = π ^ i * (star π) ^ j * w := by
    rw [heq, hz₁eq, ← hU, ← hV]
    dsimp only [w]
    ac_rfl
  have hnorm : p ^ (i + j) * normNat w = p ^ n * q := by
    have h := hz
    rw [hw, normNat_mul, normNat_mul, normNat_pow, normNat_pow, hπ, hπbar, ← pow_add] at h
    exact h
  have hwp : ¬ p ∣ normNat w := by
    have hz₂norm : normNat z₂ ∣ q * q := by
      obtain ⟨t, ht⟩ := hz₂
      exact ⟨normNat t, by simpa only [normNat_natCast, normNat_mul] using congrArg normNat ht⟩
    have hwz₂ : normNat w = normNat z₂ := by
      simp [w, normNat_unit]
    rw [hwz₂]
    intro h
    exact hpq ((hp.dvd_mul.mp (h.trans hz₂norm)).elim id id)
  have hwnz : normNat w ≠ 0 := by
    rintro h
    exact hwp (h ▸ dvd_zero p)
  have hij := congrArg (fun k : ℕ => k.factorization p) hnorm
  change (p ^ (i + j) * normNat w).factorization p = (p ^ n * q).factorization p at hij
  rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hwnz,
      Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hq] at hij
  simp only [Finsupp.add_apply, Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hwp, Nat.factorization_eq_zero_of_not_dvd hpq,
    add_zero] at hij
  have hwq : normNat w = q := by
    rw [hij] at hnorm
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) hnorm
  have hj : j = n - i := by omega
  refine ⟨i, by omega, w, hwq, ?_⟩
  simpa only [hj] using hw

#print axioms offset_gaussian_norm
#print axioms gaussian_prime_block

end MagicSquares.Witness
