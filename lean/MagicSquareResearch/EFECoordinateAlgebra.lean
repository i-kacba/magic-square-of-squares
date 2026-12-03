import Mathlib

namespace EFECoordinateAlgebra

abbrev G := GaussianInt

/-- Componentwise integral congruence, including composite and signed moduli. -/
def ModG (m : ℤ) (a b : G) : Prop :=
  a.re ≡ b.re [ZMOD m] ∧ a.im ≡ b.im [ZMOD m]

theorem ModG.refl (m : ℤ) (a : G) : ModG m a a := ⟨Int.ModEq.rfl, Int.ModEq.rfl⟩
theorem ModG.add {m : ℤ} {a b c d : G} (h : ModG m a b) (k : ModG m c d) :
    ModG m (a + c) (b + d) := ⟨h.1.add k.1, h.2.add k.2⟩
theorem ModG.sub {m : ℤ} {a b c d : G} (h : ModG m a b) (k : ModG m c d) :
    ModG m (a - c) (b - d) := ⟨h.1.sub k.1, h.2.sub k.2⟩
theorem ModG.neg {m : ℤ} {a b : G} (h : ModG m a b) : ModG m (-a) (-b) :=
  ⟨h.1.neg, h.2.neg⟩
theorem ModG.star {m : ℤ} {a b : G} (h : ModG m a b) : ModG m (star a) (star b) :=
  ⟨h.1, h.2.neg⟩
theorem ModG.mul {m : ℤ} {a b c d : G} (h : ModG m a b) (k : ModG m c d) :
    ModG m (a * c) (b * d) := by
  constructor
  · simpa only [Zsqrtd.re_mul, mul_assoc] using
      (h.1.mul k.1).add ((Int.ModEq.rfl (a := -1)).mul (h.2.mul k.2))
  · simpa only [Zsqrtd.im_mul] using (h.1.mul k.2).add (h.2.mul k.1)
theorem ModG.pow {m : ℤ} {a b : G} (h : ModG m a b) (n : ℕ) :
    ModG m (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using ModG.refl m (1 : G)
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem mod_real_axis (a : G) : ModG a.im a ⟨a.re, 0⟩ :=
  ⟨Int.ModEq.rfl, Int.modulus_modEq_zero⟩
theorem mod_imag_axis (a : G) : ModG a.re a ⟨0, a.im⟩ :=
  ⟨Int.modulus_modEq_zero, Int.ModEq.rfl⟩

theorem fourth_coords (a : G) :
    (a ^ 4).re = a.re ^ 4 - 6 * a.re ^ 2 * a.im ^ 2 + a.im ^ 4 ∧
    (a ^ 4).im = 4 * a.re * a.im * (a.re ^ 2 - a.im ^ 2) := by
  rw [show a ^ 4 = (a * a) * (a * a) by ring]
  constructor <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private theorem prime_square_not_dvd {p : ℕ} (hp : p.Prime) :
    ¬ (p : ℤ)^2 ∣ (p : ℤ) := by
  intro hd
  have h := Int.le_of_dvd (show (0 : ℤ) < p by exact_mod_cast hp.pos) hd
  have h₂ : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  nlinarith

theorem prime_norm_coords_nondvd {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hn : x ^ 2 + y ^ 2 = p) : ¬ (p : ℤ) ∣ x ∧ ¬ (p : ℤ) ∣ y := by
  have hp' := Nat.prime_iff_prime_int.mp hp
  have one {u v : ℤ} (he : u ^ 2 + v ^ 2 = p) (hu : (p : ℤ) ∣ u) : False := by
    have hv₂ : (p : ℤ) ∣ v ^ 2 := by
      rw [show v ^ 2 = (p : ℤ) - u ^ 2 by linarith only [he]]
      exact dvd_sub (dvd_refl _) (hu.trans (dvd_pow_self _ (by decide)))
    have hv := hp'.dvd_of_dvd_pow hv₂
    have hd : (p : ℤ)^2 ∣ u^2 + v^2 :=
      dvd_add (pow_dvd_pow_of_dvd hu 2) (pow_dvd_pow_of_dvd hv 2)
    rw [he] at hd
    exact prime_square_not_dvd hp hd
  exact ⟨one hn, one (u := y) (v := x) (by linarith only [hn])⟩

theorem prime_norm_coprime {p : ℕ} (hp : p.Prime) {x y : ℤ}
    (hn : x ^ 2 + y ^ 2 = p) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  let g := Int.gcd x y
  have hx : (g : ℤ) ∣ x := Int.gcd_dvd_left _ _
  have hy : (g : ℤ) ∣ y := Int.gcd_dvd_right _ _
  have hd : (g : ℤ) ∣ (p : ℤ) :=
    hn ▸ dvd_add (hx.trans (dvd_pow_self _ (by decide))) (hy.trans (dvd_pow_self _ (by decide)))
  have hd' : g ∣ p := by exact_mod_cast hd
  rcases (Nat.dvd_prime hp).mp hd' with h | h
  · exact h
  · exact ((prime_norm_coords_nondvd hp hn).1 (h ▸ hx)).elim

theorem small_cast_ne_zero {p n : ℕ} (hn : 0 < n) (hp : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro he
  exact (not_le_of_gt hp) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp he))

theorem fourth_mod_prime {p : ℕ} (hp : p.Prime) (h₅ : 5 ≤ p) {a : G}
    (hn : a.re ^ 2 + a.im ^ 2 = p) :
    ((a ^ 4).re : ZMod p) ≠ 0 ∧ ((a ^ 4).im : ZMod p) ≠ 0 ∧
      ((a ^ 4).re : ZMod p) ^ 2 + ((a ^ 4).im : ZMod p) ^ 2 = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := a.re
  let y : ZMod p := a.im
  have hxy : x ^ 2 + y ^ 2 = 0 := by
    simpa [x,y] using congrArg (Int.castRingHom (ZMod p)) hn
  have hx : x ≠ 0 := fun h =>
    (prime_norm_coords_nondvd hp hn).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have h2 : (2 : ZMod p) ≠ 0 := small_cast_ne_zero (n := 2) (by decide) (by omega)
  have h8 : (8 : ZMod p) ≠ 0 := by
    have h := pow_ne_zero 3 h2
    rw [show (2 : ZMod p)^3 = 8 by ring] at h
    exact h
  have hre : ((a ^ 4).re : ZMod p) = 8 * x ^ 4 := by
    rw [(fourth_coords a).1]
    push_cast
    change x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4 = 8 * x ^ 4
    linear_combination (y ^ 2 - 7 * x ^ 2) * hxy
  have hr : ((a ^ 4).re : ZMod p) ≠ 0 := hre ▸ mul_ne_zero h8 (pow_ne_zero 4 hx)
  have hn4 : (a ^ 4).re ^ 2 + (a ^ 4).im ^ 2 = (p : ℤ) ^ 4 := by
    rw [(fourth_coords a).1,(fourth_coords a).2,← hn]
    ring
  have hnorm : ((a ^ 4).re : ZMod p)^2 + ((a ^ 4).im : ZMod p)^2 = 0 := by
    simpa using congrArg (Int.castRingHom (ZMod p)) hn4
  refine ⟨hr, ?_, hnorm⟩
  intro he
  exact (pow_ne_zero 2 hr) (by simpa [he] using hnorm)

theorem affine_axis_nonzero {p : ℕ} (hp : p.Prime) (p5 : 5 ≤ p)
    {R I L M : ℤ} (hR : ¬ (p : ℤ) ∣ R) (hI : I ≠ 0) (hM : M ≠ 0)
    (hL : L.natAbs ≤ 6) : I * (L * R + M * (p : ℤ)^2) ≠ 0 := by
  intro h
  have h₀ := (mul_eq_zero.mp h).resolve_left hI
  by_cases hL₀ : L = 0
  · have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    exact (mul_ne_zero hM (pow_ne_zero 2 hp0)) (by simpa [hL₀] using h₀)
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hC : IsCoprime ((p : ℤ)^2) R := (hp'.coprime_iff_not_dvd.mpr hR).pow_left
  have hd : (p : ℤ)^2 ∣ L * R := ⟨-M, by linear_combination h₀⟩
  have hs : p^2 ∣ L.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (hC.dvd_of_dvd_mul_right hd)
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr hL₀) hs
  nlinarith

theorem axis_divisor {x y d : ℤ} (hc : IsCoprime y x) (n : ℕ)
    (h : 0 ≡ x^n*d [ZMOD y]) : y ∣ d :=
  hc.pow_right.dvd_of_dvd_mul_left (Int.modEq_zero_iff_dvd.mp h.symm)

theorem norm_cap {x y d : ℤ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hd : d ≠ 0) (h : x*y ∣ d) : x^2+y^2 ≤ d^2+1 := by
  obtain ⟨k,hk⟩ := h
  have hk₀ : k ≠ 0 := by intro h; exact hd (by simp [hk,h])
  have hx₂ : 1 ≤ x^2 := by nlinarith [Int.one_le_abs hx, sq_abs x]
  have hy₂ : 1 ≤ y^2 := by nlinarith [Int.one_le_abs hy, sq_abs y]
  have hk₂ : 1 ≤ k^2 := by nlinarith [Int.one_le_abs hk₀, sq_abs k]
  have h₁ := mul_nonneg (show 0 ≤ x^2-1 by linarith) (show 0 ≤ y^2-1 by linarith)
  have h₂ := mul_nonneg (sq_nonneg (x*y)) (show 0 ≤ k^2-1 by linarith)
  nlinarith [show d^2 = (x*y)^2*k^2 by rw [hk]; ring]

#print axioms fourth_mod_prime
#print axioms prime_norm_coprime
#print axioms affine_axis_nonzero
#print axioms axis_divisor
#print axioms norm_cap

end EFECoordinateAlgebra
