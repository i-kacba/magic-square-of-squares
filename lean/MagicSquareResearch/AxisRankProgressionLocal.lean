import Mathlib

/-! The 3-adic obstruction in all three orderings of a group progression
on the congruent-number curve. See the MagicNumbers proof cited in
`AxisRankProgression.md`. -/

namespace MagicSquareAxisRankProgression

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "v₃" => padicValRat 3

private theorem square_mod_three {a : ℤ} (h : IsSquare (a : ℚ)) :
    IsSquare (a : ZMod 3) :=
  (Rat.isSquare_intCast_iff.mp h).map (Int.castRingHom (ZMod 3))

/-- In a nonconstant rational square progression centered at 1, the common
difference has positive 3-adic valuation. -/
theorem val_three_of_square_neighbors {k : ℚ} (hk : k ≠ 0)
    (hp : IsSquare (1+k)) (hm : IsSquare (1-k)) : 0 < v₃ k := by
  have hd : (k.den : ℚ) ≠ 0 := by exact_mod_cast k.den_ne_zero
  have mul_den : k * (k.den : ℚ) = k.num := ((div_eq_iff hd).mp k.num_div_den).symm
  have dsq : IsSquare ((k.den : ℚ)^2) := IsSquare.sq _
  have plus : IsSquare (((k.den : ℤ)*((k.den : ℤ)+k.num) : ℤ) : ℚ) := by
    rw [show (((k.den : ℤ)*((k.den : ℤ)+k.num) : ℤ) : ℚ) = (k.den : ℚ)^2*(1+k) by
      push_cast; rw [← mul_den]; ring]
    exact dsq.mul hp
  have minus : IsSquare (((k.den : ℤ)*((k.den : ℤ)-k.num) : ℤ) : ℚ) := by
    rw [show (((k.den : ℤ)*((k.den : ℤ)-k.num) : ℤ) : ℚ) = (k.den : ℚ)^2*(1-k) by
      push_cast; rw [← mul_den]; ring]
    exact dsq.mul hm
  have prod : IsSquare ((((k.den : ℤ)^2-k.num^2) : ℤ) : ℚ) := by
    rw [show ((((k.den : ℤ)^2-k.num^2) : ℤ) : ℚ) = (k.den : ℚ)^2*((1+k)*(1-k)) by
      push_cast; rw [← mul_den]; ring]
    exact dsq.mul (hp.mul hm)
  have table : ∀ d n : ZMod 3, (d ≠ 0 ∨ n ≠ 0) →
      IsSquare (d*(d+n)) → IsSquare (d*(d-n)) → IsSquare (d^2-n^2) →
      d ≠ 0 ∧ n = 0 := by unfold IsSquare; decide +kernel
  have coprime : (k.den : ZMod 3) ≠ 0 ∨ (k.num : ZMod 3) ≠ 0 := by
    by_contra h
    push Not at h
    have hd' : 3 ∣ k.den := (ZMod.natCast_eq_zero_iff _ _).mp h.1
    have hn' : 3 ∣ k.num.natAbs :=
      Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h.2)
    have h1 := Nat.dvd_gcd hn' hd'
    rw [k.reduced.gcd_eq_one] at h1
    norm_num at h1
  have ⟨dunit, nzero⟩ := table k.den k.num coprime
    (by simpa using square_mod_three plus) (by simpa using square_mod_three minus)
    (by simpa using square_mod_three prod)
  have hdv : v₃ (k.den : ℚ) = 0 := by
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd
      (fun h => dunit ((ZMod.natCast_eq_zero_iff _ _).mpr h))]
    rfl
  have hdvd : (3 : ℤ)^1 ∣ k.num := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp nzero
  have hnv : 1 ≤ padicValInt 3 k.num :=
    ((padicValInt_dvd_iff 1 k.num).mp hdvd).resolve_left (Rat.num_ne_zero.mpr hk)
  calc
    0 < v₃ (k.num : ℚ) := by rw [padicValRat.of_int]; exact_mod_cast hnv
    _ = v₃ k := by rw [← mul_den, padicValRat.mul hk hd, hdv, add_zero]

private theorem sub_val {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : v₃ x ≠ v₃ y) : x-y ≠ 0 ∧ v₃ (x-y) = min (v₃ x) (v₃ y) := by
  have hn : x-y ≠ 0 := fun h => hne (congrArg (padicValRat 3) (sub_eq_zero.mp h))
  refine ⟨hn, ?_⟩
  simpa only [sub_eq_add_neg, padicValRat.neg] using
    padicValRat.add_eq_min (p := 3) (by simpa only [sub_eq_add_neg] using hn)
      hx (neg_ne_zero.mpr hy) (by simpa only [padicValRat.neg] using hne)

private theorem val_factors {k : ℚ} (hk : 0 < v₃ k) :
    (3-k^2 ≠ 0 ∧ v₃ (3-k^2) = 1) ∧ (1+k^2 ≠ 0 ∧ v₃ (1+k^2) = 0) ∧
      (1-k^2 ≠ 0 ∧ v₃ (1-k^2) = 0) := by
  have nk : k ≠ 0 := by rintro rfl; simp at hk
  have v3 : v₃ 3 = 1 := by decide +kernel
  have vk : v₃ (k^2) = 2*v₃ k := by simp
  have low_three : v₃ 3 < v₃ (k^2) := by omega
  have low_one : v₃ 1 < v₃ (k^2) := by simp; omega
  have low_neg : v₃ 1 < v₃ (-(k^2)) := by simpa using low_one
  refine ⟨?_, ?_, ?_⟩
  · have H := sub_val (by norm_num : (3 : ℚ) ≠ 0) (pow_ne_zero 2 nk) low_three.ne
    rwa [min_eq_left low_three.le, v3] at H
  · have H := sub_val (by norm_num : (1 : ℚ) ≠ 0) (neg_ne_zero.mpr (pow_ne_zero 2 nk)) low_neg.ne
    rwa [min_eq_left low_neg.le, padicValRat.one, sub_neg_eq_add] at H
  · have H := sub_val (by norm_num : (1 : ℚ) ≠ 0) (pow_ne_zero 2 nk) low_one.ne
    rwa [min_eq_left low_one.le, padicValRat.one] at H

private theorem square_value_even {z : ℚ} (hsq : IsSquare z) : ∃ h : ℤ, v₃ z = 2*h := by
  obtain ⟨r, hr⟩ := hsq.exists_sq
  exact ⟨v₃ r, by rw [hr]; simp⟩

/-- The residual equation when the group midpoint is also the x-midpoint
has no nonzero rational square solution. -/
theorem midpoint_residual_excluded {k z : ℚ} (hk : 0 < v₃ k) (hz : z ≠ 0)
    (hs : IsSquare z) : z*(3-k^2) ≠ 1+k^2 := by
  intro eq
  obtain ⟨⟨a, va⟩, ⟨_, vc⟩, _⟩ := val_factors hk
  have v := congrArg (padicValRat 3) eq
  rw [padicValRat.mul hz a, va, vc] at v
  obtain ⟨h, hh⟩ := square_value_even hs
  omega

/-- The residual equation when either group endpoint is the x-midpoint
has no nonzero rational square solution. -/
theorem endpoint_residual_excluded {k z : ℚ} (hk : 0 < v₃ k) (hz : z ≠ 0)
    (hs : IsSquare z) :
    (z*(3-k^2)-(1+k^2))^2 ≠ 36*z*(1-k^2)*(z^2-k^2) := by
  intro eq
  obtain ⟨⟨a, va⟩, ⟨c, vc⟩, ⟨b, vb⟩⟩ := val_factors hk
  obtain ⟨h, hh⟩ := square_value_even hs
  have vzA : v₃ (z*(3-k^2)) = v₃ z+1 := by rw [padicValRat.mul hz a, va]
  obtain ⟨left_ne, vl⟩ := sub_val (mul_ne_zero hz a) c (by rw [vzA, vc]; omega)
  by_cases right_zero : z^2-k^2 = 0
  · rw [right_zero, mul_zero] at eq
    exact pow_ne_zero 2 left_ne eq
  have v36 : v₃ 36 = 2 := by decide +kernel
  have H := congrArg (padicValRat 3) eq
  rw [padicValRat.pow, vl, vzA, vc,
    padicValRat.mul (mul_ne_zero (mul_ne_zero (by norm_num) hz) b) right_zero,
    padicValRat.mul (mul_ne_zero (by norm_num) hz) b,
    padicValRat.mul (by norm_num) hz, v36, vb] at H
  have vk₂ : v₃ (k^2) = 2*v₃ k := by simp
  have vz₂ : v₃ (z^2) = 2*v₃ z := by simp
  by_cases hpos : 0 ≤ v₃ z
  · have hl : 0 ≤ v₃ (z^2-k^2) := by
      have low := padicValRat.min_le_padicValRat_add (p := 3)
        (show z^2 + -(k^2) ≠ 0 by simpa only [sub_eq_add_neg] using right_zero)
      rw [padicValRat.neg, ← sub_eq_add_neg, vk₂, vz₂] at low
      exact (le_min (by omega) (by omega)).trans low
    rw [min_eq_right (by omega)] at H
    omega
  · have nk : k ≠ 0 := by rintro rfl; simp at hk
    have lt : v₃ (z^2) < v₃ (k^2) := by omega
    have vr := (sub_val (pow_ne_zero 2 hz) (pow_ne_zero 2 nk) lt.ne).2
    rw [min_eq_left lt.le, vz₂] at vr
    rw [min_eq_left (by omega), vr] at H
    omega

#print axioms val_three_of_square_neighbors
#print axioms midpoint_residual_excluded
#print axioms endpoint_residual_excluded

end MagicSquareAxisRankProgression
