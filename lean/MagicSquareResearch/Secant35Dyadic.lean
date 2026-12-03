import MagicSquareResearch.Descent195Classes

/-! The measure for explicit descent on the plus curve. -/

namespace MagicSquareSecant35

def Split (x : ℚ) : Prop := 256 < x ∧ IsSquare x ∧ IsSquare (x - 81) ∧ IsSquare (x - 256)

def Dup (x : ℚ) : ℚ := (x ^ 2 - 20736) ^ 2 / (4 * x * (x - 81) * (x - 256))

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local notation "v₂" => padicValRat 2

private theorem v_four : v₂ 4 = 2 := by decide +kernel
private theorem v_81 : v₂ 81 = 0 := by decide +kernel
private theorem v_256 : v₂ 256 = 8 := by decide +kernel
private theorem v_20736 : v₂ 20736 = 8 := by decide +kernel

theorem v_sub_lt {x y : ℚ} (h : x - y ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hv : v₂ x < v₂ y) : v₂ (x - y) = v₂ x := by
  rw [sub_eq_add_neg] at h ⊢
  exact padicValRat.add_eq_of_lt h hx (neg_ne_zero.mpr hy) (by simpa using hv)

private theorem mod4 :
    ∀ a b d : ZMod 4, d.val % 2 = 1 → a ^ 2 - b ^ 2 = d ^ 2 → a.val % 2 = 1 := by decide +kernel

theorem integral_square_unit {x : ℚ} (a : ℕ) (ha : (a : ZMod 4) = 1)
    (hs : IsSquare x) (ht : IsSquare (x - a)) (hv : 0 ≤ v₂ x) : v₂ x = 0 := by
  obtain ⟨s, xs⟩ := hs.exists_sq
  obtain ⟨t, xt⟩ := ht.exists_sq
  have vs : 0 ≤ v₂ s := by
    rw [xs, padicValRat.pow] at hv
    norm_num at hv
    omega
  have denSq : t.den ^ 2 = s.den ^ 2 := by
    have e := Rat.sub_natCast_den x a
    change (x - a).den = x.den at e
    rw [xt, xs, Rat.den_pow, Rat.den_pow] at e
    exact e
  have denEq : t.den = s.den := by
    have e : (t.den : ℤ) ^ 2 = (s.den : ℤ) ^ 2 := by exact_mod_cast denSq
    have e' := (sq_eq_sq₀ (show (0 : ℤ) ≤ t.den by positivity) (show (0 : ℤ) ≤ s.den by positivity)).mp e
    exact_mod_cast e'
  have denOdd : ¬2 ∣ s.den := by
    intro hd
    have nOdd : ¬2 ∣ s.num.natAbs := fun hn =>
      Nat.prime_two.not_dvd_one (s.reduced.gcd_eq_one ▸ Nat.dvd_gcd hn hd)
    have vp := one_le_padicValNat_of_dvd s.den_ne_zero hd
    change (↑(padicValNat 2 s.num.natAbs) : ℤ) - ↑(padicValNat 2 s.den) ≥ 0 at vs
    rw [padicValNat.eq_zero_of_not_dvd nOdd] at vs
    omega
  have ds : (s.den : ℚ) ≠ 0 := by exact_mod_cast s.den_ne_zero
  have sq : s ^ 2 - t ^ 2 = a := by linarith only [xs, xt]
  have intEq : s.num ^ 2 - t.num ^ 2 = (a : ℤ) * (s.den : ℤ) ^ 2 := by
    have e : (s.num : ℚ) ^ 2 - (t.num : ℚ) ^ 2 = (a : ℚ) * (s.den : ℚ) ^ 2 := by
      rw [← s.num_div_den, ← t.num_div_den, denEq] at sq
      field_simp [ds] at sq
      linear_combination sq
    exact_mod_cast e
  have zEq : (s.num : ZMod 4) ^ 2 - (t.num : ZMod 4) ^ 2 = (s.den : ZMod 4) ^ 2 := by
    have e := congrArg (fun z : ℤ => (z : ZMod 4)) intEq
    change ((s.num ^ 2 - t.num ^ 2 : ℤ) : ZMod 4) = (((a : ℤ) * (s.den : ℤ) ^ 2 : ℤ) : ZMod 4) at e
    push_cast at e
    simpa only [ha, one_mul] using e
  have p := mod4 s.num t.num s.den (by rw [ZMod.val_natCast]; omega) zEq
  have nOdd : ¬2 ∣ s.num.natAbs := by
    intro hh
    have hd : (2 : ℤ) ∣ s.num := Int.natAbs_dvd_natAbs.mp (by change 2 ∣ s.num.natAbs; exact hh)
    have e := ZMod.val_intCast (n := 4) s.num
    omega
  have vu : v₂ s = 0 := by
    change (↑(padicValNat 2 s.num.natAbs) : ℤ) - ↑(padicValNat 2 s.den) = 0
    simp [padicValNat.eq_zero_of_not_dvd nOdd, padicValNat.eq_zero_of_not_dvd denOdd]
  rw [xs, padicValRat.pow, vu, mul_zero]

theorem dup_valuation {x : ℚ} (h : Split x) :
    (-v₂ x).toNat < (-v₂ (Dup x)).toNat := by
  obtain ⟨hx, hsq, hs81, hs256⟩ := h
  have hx0 : x ≠ 0 := by linarith
  have h81 : x - 81 ≠ 0 := by linarith
  have h256 : x - 256 ≠ 0 := by linarith
  have hn : x ^ 2 - 20736 ≠ 0 := by
    rw [show x ^ 2 - 20736 = (x - 144) * (x + 144) by ring]
    exact mul_ne_zero (by linarith) (by linarith)
  have hden : 4 * x * (x - 81) * (x - 256) ≠ 0 := by positivity
  have form : v₂ (Dup x) =
      2 * v₂ (x ^ 2 - 20736) - (2 + v₂ x + v₂ (x - 81) + v₂ (x - 256)) := by
    rw [Dup, padicValRat.div (pow_ne_zero _ hn) hden, padicValRat.pow,
      padicValRat.mul (by positivity) h256, padicValRat.mul (by positivity) h81,
      padicValRat.mul (by norm_num) hx0, v_four]
    norm_num
  by_cases hv : v₂ x < 0
  · have e81 := v_sub_lt h81 hx0 (by norm_num : (81 : ℚ) ≠ 0) (by rwa [v_81])
    have e256 := v_sub_lt h256 hx0 (by norm_num : (256 : ℚ) ≠ 0) (by rw [v_256]; omega)
    have en := v_sub_lt hn (pow_ne_zero _ hx0) (by norm_num : (20736 : ℚ) ≠ 0)
      (by rw [padicValRat.pow, v_20736]; norm_num; omega)
    rw [e81, e256, en, padicValRat.pow] at form
    norm_num at form
    omega
  · have vu := integral_square_unit 81 (by decide +kernel) hsq hs81 (le_of_not_gt hv)
    have e256 := v_sub_lt h256 hx0 (by norm_num : (256 : ℚ) ≠ 0) (by rw [v_256, vu]; decide)
    have en := v_sub_lt hn (pow_ne_zero _ hx0) (by norm_num : (20736 : ℚ) ≠ 0)
      (by rw [padicValRat.pow, v_20736, vu]; norm_num)
    have low := padicValRat.min_le_padicValRat_add (p := 2)
      (show x + -81 ≠ 0 by simpa only [← sub_eq_add_neg] using h81)
    rw [padicValRat.neg, v_81, vu, min_self, ← sub_eq_add_neg] at low
    rw [e256, en, padicValRat.pow, vu] at form
    norm_num at form
    omega

#print axioms dup_valuation

end MagicSquareSecant35
