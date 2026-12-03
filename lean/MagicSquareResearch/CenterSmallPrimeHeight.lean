import MagicSquareResearch.CenterSmallPrimeGrid

/-! A real size bound on the depths that are unrestricted by the local square test. -/

namespace MagicSquareCenter.PrimeSlopes

private theorem oriented_pair_bound {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    {E D x y : ℤ} {n : ℕ} (hE : 0 < E) (hEunit : ¬ (p : ℤ) ∣ E)
    (hD : D ≠ 0) (hd : (p : ℤ)^n ∣ D)
    (hx : x^2 = E^2 + D) (hy : y^2 = E^2 - D) :
    (p : ℤ)^(2*n) < 2*E := by
  have P := Nat.prime_iff_prime_int.mp hp
  have np2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have H : p ∣ 2 := by exact_mod_cast h
    exact hodd ((Nat.dvd_prime Nat.prime_two).mp H |>.resolve_left hp.ne_one)
  have np2E : ¬ (p : ℤ) ∣ 2*E := fun h =>
    (P.dvd_or_dvd h).elim np2 hEunit
  have orient {z : ℤ} (hz : (p : ℤ)^n ∣ (z-E)*(z+E)) :
      ∃ Z : ℤ, Z^2 = z^2 ∧ (p : ℤ)^n ∣ Z-E := by
    by_cases h : (p : ℤ) ∣ z-E
    · have h' : ¬ (p : ℤ) ∣ z+E := by
        intro hplus
        apply np2E
        have hdiv := dvd_sub hplus h
        rwa [show (z+E)-(z-E) = 2*E by ring] at hdiv
      exact ⟨z, rfl, P.pow_dvd_of_dvd_mul_right n h' hz⟩
    · refine ⟨-z, by ring, ?_⟩
      rw [show -z-E = -(z+E) by ring, dvd_neg]
      exact P.pow_dvd_of_dvd_mul_left n h hz
  obtain ⟨X, hX, hXd⟩ := orient
    (show (p : ℤ)^n ∣ (x-E)*(x+E) by
      rwa [show (x-E)*(x+E) = D by linear_combination hx])
  obtain ⟨Y, hY, hYd⟩ := orient
    (show (p : ℤ)^n ∣ (y-E)*(y+E) by
      rw [show (y-E)*(y+E) = -D by linear_combination hy, dvd_neg]; exact hd)
  have sums : X^2 + Y^2 = 2*E^2 := by linarith only [hX, hY, hx, hy]
  have hxy : X ≠ Y := by
    intro h
    apply hD
    rw [h] at hX
    linarith only [hX, hY, hx, hy]
  let L := 2*E-X-Y
  have hL : (p : ℤ)^(2*n) ∣ L := by
    apply P.pow_dvd_of_dvd_mul_left _ np2E
    rw [show 2*E*L = (X-E)^2 + (Y-E)^2 by dsimp [L]; linear_combination -sums]
    have hX2 := pow_dvd_pow_of_dvd hXd 2
    have hY2 := pow_dvd_pow_of_dvd hYd 2
    rw [← Nat.mul_comm n 2, pow_mul]
    exact dvd_add hX2 hY2
  have sqmod : ∀ t : ZMod 2, t^2 = t := by decide
  have hcast := congrArg (fun z : ℤ => (z : ZMod 2)) sums
  push_cast at hcast
  have addZero : (X : ZMod 2) + (Y : ZMod 2) = 0 := by
    simpa only [sqmod, show (2 : ZMod 2) = 0 by decide, zero_mul] using hcast
  have hLeven : (2 : ℤ) ∣ L := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd L 2).mp
    dsimp [L]
    push_cast
    rw [show (2 : ZMod 2) = 0 by decide, zero_mul, sub_sub, addZero, sub_zero]
  obtain ⟨v, hv⟩ := hLeven
  have hLv : (p : ℤ)^(2*n) ∣ v :=
    P.pow_dvd_of_dvd_mul_left _ np2 (hv ▸ hL)
  have hLboth : 2*(p : ℤ)^(2*n) ∣ L := by
    rw [hv]
    exact mul_dvd_mul_left 2 hLv
  have hs : (X+Y)^2 < (2*E)^2 := by
    nlinarith only [sums, sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)]
  have habs : |X+Y| < 2*E := (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp
    (by simpa only [sq_abs] using hs)
  obtain ⟨hl, hh⟩ := abs_lt.mp habs
  have hLpos : 0 < L := by dsimp [L]; omega
  have hLlarge := Int.le_of_dvd hLpos hLboth
  dsimp [L] at hLlarge
  omega

/-- A nonzero offset divisible by `p^(2*k+n)` at a center root `p^k*E`,
with `p ∤ E`, forces the strict bound `p^(2*n) < 2*E`. -/
theorem grid_high_depth_bound {e E : ℕ} {a b : ℤ} {i : Fin 4} {p k n : ℕ}
    (hp : p.Prime) (hodd : p ≠ 2) (hE : 0 < E) (hEunit : ¬ p ∣ E)
    (he : e = p^k*E) (hi : directions a b i ≠ 0)
    (hd : (p : ℤ)^(2*k+n) ∣ directions a b i)
    (hs : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    (p : ℤ)^(2*n) < 2*(E : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let d := directions a b i
  have ecast : (e : ℤ) = (p : ℤ)^k*(E : ℤ) := by exact_mod_cast he
  have pnonzero : (p : ℤ)^(2*k) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hdiv : (p : ℤ)^(2*k) ∣ d := (pow_dvd_pow _ (by omega)).trans hd
  obtain ⟨D, hD⟩ := hdiv
  have hDn : (p : ℤ)^n ∣ D := by
    change (p : ℤ)^(2*k+n) ∣ d at hd
    rw [hD, pow_add, mul_dvd_mul_iff_left pnonzero] at hd
    exact hd
  have D0 : D ≠ 0 := by
    intro hz
    apply hi
    change d = 0
    rw [hD, hz, mul_zero]
  have Ep2 : (e : ℤ)^2 = (p : ℤ)^(2*k)*(E : ℤ)^2 := by
    rw [ecast, mul_pow, ← pow_mul, Nat.mul_comm k 2]
  have scale_root {x : ℕ} {s : ℤ} (pos : 0 < s) (h : s = (x : ℤ)^2)
      (hx : (p : ℤ)^(2*k) ∣ s) :
      ∃ X : ℤ, (x : ℤ) = (p : ℤ)^k*X := by
    have x0 : x ≠ 0 := fun h0 => by simp [h0, h] at pos
    rw [h] at hx
    have H : p^(2*k) ∣ x^2 := by exact_mod_cast hx
    have L := (padicValNat_dvd_iff_le (pow_ne_zero _ x0)).mp H
    rw [padicValNat.pow] at L
    obtain ⟨X, hX⟩ := (padicValNat_dvd_iff_le x0).mpr (show k ≤ padicValNat p x by omega)
    exact ⟨X, by exact_mod_cast hX⟩
  obtain ⟨⟨hpos, x, hx⟩, hneg, y, hy⟩ := integer_grid_pair hs i
  change (e : ℤ)^2 + d = (x : ℤ)^2 at hx
  change (e : ℤ)^2 - d = (y : ℤ)^2 at hy
  have divPlus : (p : ℤ)^(2*k) ∣ (e : ℤ)^2 + d := by
    rw [Ep2, hD, ← mul_add]
    exact dvd_mul_right _ _
  have divMinus : (p : ℤ)^(2*k) ∣ (e : ℤ)^2 - d := by
    rw [Ep2, hD, ← mul_sub]
    exact dvd_mul_right _ _
  obtain ⟨X, hX⟩ := scale_root hpos hx divPlus
  obtain ⟨Y, hY⟩ := scale_root hneg hy divMinus
  have Xsq : X^2 = (E : ℤ)^2 + D := by
    have H := hx.symm
    rw [hX, mul_pow, ← pow_mul, Nat.mul_comm k 2, Ep2, hD, ← mul_add] at H
    exact mul_left_cancel₀ pnonzero H
  have Ysq : Y^2 = (E : ℤ)^2 - D := by
    have H := hy.symm
    rw [hY, mul_pow, ← pow_mul, Nat.mul_comm k 2, Ep2, hD, ← mul_sub] at H
    exact mul_left_cancel₀ pnonzero H
  exact oriented_pair_bound hp hodd (by exact_mod_cast hE)
    (by exact_mod_cast hEunit) D0 hDn Xsq Ysq

end MagicSquareCenter.PrimeSlopes
