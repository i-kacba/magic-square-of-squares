import Mathlib

/-! The duplication map strictly increases the power of two in the denominator
on the locus where all three factors are nonzero squares. -/

namespace MagicSquareDescent195

def Dup (x : ℚ) : ℚ := (x ^ 2 - 625) ^ 2 / (4 * x * (x - 1) * (x - 625))

def Split (x : ℚ) : Prop := 625 < x ∧ IsSquare x ∧ IsSquare (x - 1) ∧ IsSquare (x - 625)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "v₂" => padicValRat 2

private theorem val_const (n k : ℕ) (hn : n ≠ 0) (hd : 2 ^ k ∣ n)
    (hnd : ¬2 ^ (k + 1) ∣ n) : v₂ (n : ℚ) = (k : ℤ) := by
  rw [padicValRat.of_nat]
  have low := (padicValNat_dvd_iff_le (p := 2) hn).mp hd
  have high := mt (padicValNat_dvd_iff_le (p := 2) hn).mpr hnd
  omega

private theorem val_two : v₂ 2 = 1 :=
  val_const 2 1 (by decide) (by decide) (by decide)
private theorem val_four : v₂ 4 = 2 :=
  val_const 4 2 (by decide) (by decide) (by decide)
private theorem val_24 : v₂ 24 = 3 :=
  val_const 24 3 (by decide) (by decide) (by decide)
private theorem val_26 : v₂ 26 = 1 :=
  val_const 26 1 (by decide) (by decide) (by decide)
private theorem val_624 : v₂ 624 = 4 :=
  val_const 624 4 (by decide) (by decide) (by decide)
private theorem val_625 : v₂ 625 = 0 :=
  val_const 625 0 (by decide) (by decide) (by decide)

private theorem odd_square_zmod :
    ∀ a b : ZMod 8, a.val % 2 = 1 → b.val % 2 = 1 → a ^ 2 = b ^ 2 := by decide +kernel

private theorem odd_square_diff {q : ℚ} (hq : q ≠ 0) (hv : v₂ q = 0)
    (hne : q ^ 2 - 1 ≠ 0) : 3 ≤ v₂ (q ^ 2 - 1) := by
  let a := q.num
  let b : ℤ := q.den
  have ha : a ≠ 0 := Rat.num_ne_zero.mpr hq
  have habs : a.natAbs ≠ 0 := by omega
  have hb : b ≠ 0 := by dsimp [b]; exact_mod_cast q.den_ne_zero
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hvEq : padicValNat 2 a.natAbs = padicValNat 2 q.den := by
    change (↑(padicValNat 2 a.natAbs) : ℤ) - ↑(padicValNat 2 q.den) = 0 at hv
    omega
  have db : ¬2 ∣ q.den := by
    intro hd
    have da : 2 ∣ a.natAbs :=
      (dvd_iff_padicValNat_ne_zero habs).mpr (hvEq ▸ (dvd_iff_padicValNat_ne_zero q.den_ne_zero).mp hd)
    have h := q.reduced.gcd_eq_one
    have := Nat.dvd_gcd da hd
    change 2 ∣ Nat.gcd a.natAbs q.den at this
    rw [h] at this
    exact (by decide : ¬2 ∣ (1 : ℕ)) this
  have da : ¬(2 : ℤ) ∣ a := by
    have : ¬2 ∣ a.natAbs := by
      rw [dvd_iff_padicValNat_ne_zero habs, hvEq, ← dvd_iff_padicValNat_ne_zero q.den_ne_zero]
      exact db
    intro ha
    exact this (by simpa using Int.natAbs_dvd_natAbs.mpr ha)
  have db' : ¬(2 : ℤ) ∣ b := by dsimp [b]; exact_mod_cast db
  have ha8 := ZMod.val_intCast (n := 8) a
  have hb8 := ZMod.val_intCast (n := 8) b
  have h8 : ((a : ZMod 8) ^ 2) = (b : ZMod 8) ^ 2 :=
    odd_square_zmod a b (by omega) (by omega)
  let c := a ^ 2 - b ^ 2
  have hc8 : (8 : ℤ) ∣ c := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd c 8).mp
    push_cast [c]
    rw [h8, sub_self]
  have hqf : q = (a : ℚ) / b := by simpa [a, b] using q.num_div_den.symm
  have hfrac : q ^ 2 - 1 = (c : ℚ) / (b : ℚ) ^ 2 := by
    rw [hqf]
    push_cast [c]
    field_simp
  have hc : c ≠ 0 := by
    intro he
    apply hne
    simp [hfrac, he]
  have hcabs : c.natAbs ≠ 0 := by omega
  have cv : 3 ≤ padicValNat 2 c.natAbs :=
    (padicValNat_dvd_iff_le hcabs).mp (by simpa using Int.natAbs_dvd_natAbs.mpr hc8)
  have bv : v₂ (b : ℚ) = 0 := by
    rw [padicValRat.of_int]
    change (↑(padicValNat 2 q.den) : ℤ) = 0
    simp [padicValNat.eq_zero_of_not_dvd db]
  rw [hfrac, padicValRat.div (by exact_mod_cast hc) (pow_ne_zero _ hbq),
    padicValRat.pow, bv, mul_zero, sub_zero, padicValRat.of_int]
  exact_mod_cast cv

private theorem square_unit_diff {a : ℚ} (ha : IsSquare a) (ha0 : a ≠ 0) (hv : v₂ a = 0)
    (hne : a - 1 ≠ 0) : 3 ≤ v₂ (a - 1) := by
  obtain ⟨q, hq⟩ := (isSquare_iff_exists_sq a).mp ha
  have hq0 : q ≠ 0 := fun eq => ha0 (by simp [hq, eq])
  rw [hq] at hv hne ⊢
  have hqv : v₂ q = 0 := by rw [padicValRat.pow] at hv; norm_num at hv; omega
  exact odd_square_diff hq0 hqv hne

private theorem val_sub_of_lt {a b : ℚ} (h : a - b ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : v₂ a < v₂ b) : v₂ (a - b) = v₂ a := by
  rw [sub_eq_add_neg] at h ⊢
  exact padicValRat.add_eq_of_lt h ha (neg_ne_zero.mpr hb) (by simpa using hv)

private theorem val_sub_of_gt {a b : ℚ} (h : a - b ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (hv : v₂ b < v₂ a) : v₂ (a - b) = v₂ b := by
  rw [← padicValRat.neg (a - b), neg_sub]
  exact val_sub_of_lt (by rwa [← neg_sub, neg_ne_zero]) hb ha hv

theorem dup_valuation {x : ℚ} (h : Split x) :
    (-v₂ x).toNat < (-v₂ (Dup x)).toNat := by
  obtain ⟨hx, hsq, hs1, hs625⟩ := h
  have hx0 : x ≠ 0 := by linarith
  have h1 : x - 1 ≠ 0 := by linarith
  have h625 : x - 625 ≠ 0 := by linarith
  have h25 : x - 25 ≠ 0 := by linarith
  have hp25 : x + 25 ≠ 0 := by linarith
  have hn : x ^ 2 - 625 ≠ 0 := by
    rw [show x ^ 2 - 625 = (x - 25) * (x + 25) by ring]
    exact mul_ne_zero h25 hp25
  have hden : 4 * x * (x - 1) * (x - 625) ≠ 0 := by positivity
  have form : v₂ (Dup x) =
      2 * v₂ (x ^ 2 - 625) - (2 + v₂ x + v₂ (x - 1) + v₂ (x - 625)) := by
    rw [Dup, padicValRat.div (pow_ne_zero _ hn) hden, padicValRat.pow,
      padicValRat.mul (by positivity) h625, padicValRat.mul (by positivity) h1,
      padicValRat.mul (by norm_num) hx0, val_four]
    norm_num
  by_cases hv : v₂ x < 0
  · have e1 := val_sub_of_lt h1 hx0 (by norm_num : (1 : ℚ) ≠ 0) (by simpa using hv)
    have e625 := val_sub_of_lt h625 hx0 (by norm_num : (625 : ℚ) ≠ 0) (by rwa [val_625])
    have hn' := val_sub_of_lt hn (pow_ne_zero _ hx0) (by norm_num : (625 : ℚ) ≠ 0)
      (by rw [padicValRat.pow, val_625]; norm_num; omega)
    rw [e1, e625, hn', padicValRat.pow] at form
    norm_num at form
    omega
  · have vx : v₂ x = 0 := by
      by_contra ht
      obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq x).mp hsq
      have even : v₂ x = 2 * v₂ r := by rw [hr, padicValRat.pow]; norm_num
      have vpos : 1 < v₂ x := by omega
      have e1 := val_sub_of_gt h1 hx0 (by norm_num : (1 : ℚ) ≠ 0) (by simpa using show 0 < v₂ x by omega)
      have hd : (x - 1) - 1 ≠ 0 := by linarith
      have low := square_unit_diff hs1 h1 (by simp [e1]) hd
      have e2 := val_sub_of_gt (show x - 2 ≠ 0 by linarith) hx0
        (by norm_num : (2 : ℚ) ≠ 0) (by rwa [val_two])
      rw [show x - 1 - 1 = x - 2 by ring, e2, val_two] at low
      omega
    have low1 := square_unit_diff hsq hx0 vx h1
    obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq (x - 1)).mp hs1
    have ev1 : v₂ (x - 1) = 2 * v₂ r := by rw [hr, padicValRat.pow]; norm_num
    have v1 : 4 ≤ v₂ (x - 1) := by omega
    have v625 : 4 ≤ v₂ (x - 625) := by
      have h := padicValRat.min_le_padicValRat_add (p := 2)
        (show (x - 1) + (-624) ≠ 0 by convert h625 using 1; ring)
      rw [padicValRat.neg, val_624, show (x - 1) + (-624) = x - 625 by ring] at h
      omega
    have minus : v₂ (x - 25) = 3 := by
      rw [show x - 25 = (x - 1) - 24 by ring]
      rw [val_sub_of_gt (by convert h25 using 1; ring) h1
        (by norm_num : (24 : ℚ) ≠ 0) (by rw [val_24]; omega), val_24]
    have plus : v₂ (x + 25) = 1 := by
      rw [show x + 25 = 26 + (x - 1) by ring]
      rw [padicValRat.add_eq_of_lt (by convert hp25 using 1; ring)
        (by norm_num : (26 : ℚ) ≠ 0) h1 (by rw [val_26]; omega), val_26]
    rw [show x ^ 2 - 625 = (x - 25) * (x + 25) by ring,
      padicValRat.mul h25 hp25, minus, plus, vx] at form
    omega

#print axioms dup_valuation

end MagicSquareDescent195
