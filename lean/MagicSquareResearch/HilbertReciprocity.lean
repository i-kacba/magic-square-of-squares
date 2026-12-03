import MagicSquareResearch.Corner5544Pairing

/-! Rational Hilbert reciprocity for the arithmetic formula `hilbertFormula`
of `Corner5544Pairing`. On nonzero integers the formula is symmetric and
multiplicative in each argument. The product formula therefore reduces to the
generators `-1` and the primes, where it is quadratic reciprocity with both
supplementary laws from Mathlib. -/

namespace MagicSquareCorner5544

namespace Hilbert

/-- The parity sign used inside `hilbertFormula`. -/
def sgnZ (k : ℤ) : ℤ := if k % 2 = 0 then 1 else -1
def epsU (u : ℤ) : ℤ := (u - 1) / 2
def omgU (u : ℤ) : ℤ := (u ^ 2 - 1) / 8
def legE (p : ℕ) (w : ℤ) : ℤ :=
  if (w % (p : ℤ)) ^ ((p - 1) / 2) % (p : ℤ) = 1 then 1 else -1

/-- `hilbertFormula` with its local definitions named. -/
def hf (p : ℕ) (x y : ℤ) : ℤ :=
  if p = 2 then
    sgnZ (epsU (unitPart p x) * epsU (unitPart p y) + (vp p x : ℤ) * omgU (unitPart p y) +
      (vp p y : ℤ) * omgU (unitPart p x))
  else
    sgnZ ((vp p x * vp p y * ((p - 1) / 2) : ℕ) : ℤ) *
      legE p (unitPart p x) ^ vp p y * legE p (unitPart p y) ^ vp p x

theorem hf_eq (p : ℕ) (x y : ℤ) : hilbertFormula p x y = hf p x y := rfl

theorem hf_two (x y : ℤ) : hf 2 x y = sgnZ (epsU (unitPart 2 x) * epsU (unitPart 2 y) +
    (vp 2 x : ℤ) * omgU (unitPart 2 y) + (vp 2 y : ℤ) * omgU (unitPart 2 x)) := by
  unfold hf; rw [if_pos rfl]

theorem hf_odd {p : ℕ} (h2 : p ≠ 2) (x y : ℤ) : hf p x y =
    sgnZ ((vp p x * vp p y * ((p - 1) / 2) : ℕ) : ℤ) *
      legE p (unitPart p x) ^ vp p y * legE p (unitPart p y) ^ vp p x := by
  unfold hf; rw [if_neg h2]

-- ### Signs

theorem sgnZ_add (m n : ℤ) : sgnZ (m + n) = sgnZ m * sgnZ n := by
  unfold sgnZ; split_ifs <;> omega

theorem sgnZ_congr {m n : ℤ} (h : (2 : ℤ) ∣ m - n) : sgnZ m = sgnZ n := by
  unfold sgnZ; split_ifs <;> omega

theorem sgnZ_neg (k : ℤ) : sgnZ (-k) = sgnZ k := by
  unfold sgnZ; split_ifs <;> omega

theorem sgnZ_zero : sgnZ 0 = 1 := rfl

theorem sgnZ_mul_self (k : ℤ) : sgnZ (k * k) = sgnZ k := by
  apply sgnZ_congr
  obtain ⟨r, hr⟩ := Int.even_mul_succ_self (k - 1)
  exact ⟨r, by linear_combination hr⟩

theorem sgnZ_sq (k : ℤ) : sgnZ k * sgnZ k = 1 := by
  unfold sgnZ; split_ifs <;> norm_num

theorem sgnZ_natCast (n : ℕ) : sgnZ (n : ℤ) = (-1) ^ n := by
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow]; unfold sgnZ
    rw [if_pos (by obtain ⟨r, hr⟩ := h; omega)]
  · rw [h.neg_one_pow]; unfold sgnZ
    rw [if_neg (by obtain ⟨r, hr⟩ := h; omega)]

theorem sgnZ_eq_one_or (k : ℤ) : sgnZ k = 1 ∨ sgnZ k = -1 := by
  unfold sgnZ; split_ifs <;> simp

theorem legE_eq_one_or (p : ℕ) (w : ℤ) : legE p w = 1 ∨ legE p w = -1 := by
  unfold legE; split_ifs <;> simp

-- ### Valuations and unit parts

theorem vp_mul {p : ℕ} (hp : p.Prime) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    vp p (x * y) = vp p x + vp p y := by
  have := Fact.mk hp
  simp only [vp, Int.natAbs_mul]
  exact padicValNat.mul (Int.natAbs_ne_zero.mpr hx) (Int.natAbs_ne_zero.mpr hy)

theorem pow_vp_dvd (p : ℕ) (x : ℤ) : (p : ℤ) ^ vp p x ∣ x := by
  have h : p ^ vp p x ∣ x.natAbs := pow_padicValNat_dvd
  exact_mod_cast Int.ofNat_dvd_left.mpr h

theorem unitPart_spec (p : ℕ) (x : ℤ) : (p : ℤ) ^ vp p x * unitPart p x = x :=
  Int.mul_ediv_cancel' (pow_vp_dvd p x)

theorem unitPart_not_dvd {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    ¬ (p : ℤ) ∣ unitPart p x := by
  have := Fact.mk hp
  rintro ⟨k, hk⟩
  have hs := unitPart_spec p x
  have h1 : ((p ^ (vp p x + 1) : ℕ) : ℤ) ∣ x :=
    ⟨k, by push_cast; linear_combination -hs + (p : ℤ) ^ vp p x * hk⟩
  exact pow_succ_padicValNat_not_dvd (Int.natAbs_ne_zero.mpr hx) (Int.ofNat_dvd_left.mp h1)

theorem unitPart_mul {p : ℕ} (hp : p.Prime) {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) :
    unitPart p (x * y) = unitPart p x * unitPart p y := by
  have hne : (p : ℤ) ^ vp p (x * y) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hsx := unitPart_spec p x
  have hsy := unitPart_spec p y
  have e : x * y = (p : ℤ) ^ vp p (x * y) * (unitPart p x * unitPart p y) := by
    rw [vp_mul hp hx hy, pow_add]
    linear_combination (-y) * hsx + (-((p : ℤ) ^ vp p x * unitPart p x)) * hsy
  calc unitPart p (x * y) = x * y / (p : ℤ) ^ vp p (x * y) := rfl
    _ = (p : ℤ) ^ vp p (x * y) * (unitPart p x * unitPart p y) / (p : ℤ) ^ vp p (x * y) := by
        rw [← e]
    _ = unitPart p x * unitPart p y := Int.mul_ediv_cancel_left _ hne

theorem unit_ne_zero {p : ℕ} (hp : p.Prime) {x : ℤ} (hx : x ≠ 0) :
    ((unitPart p x : ℤ) : ZMod p) ≠ 0 := by
  have := Fact.mk hp
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact unitPart_not_dvd hp hx

theorem unit_odd {x : ℤ} (hx : x ≠ 0) : unitPart 2 x % 2 = 1 := by
  have h := unitPart_not_dvd Nat.prime_two hx
  rcases Int.emod_two_eq_zero_or_one (unitPart 2 x) with h' | h'
  · exact absurd (by exact_mod_cast Int.dvd_of_emod_eq_zero h') h
  · exact h'

theorem vp_eq_zero {p : ℕ} {x : ℤ} (h : ¬ p ∣ x.natAbs) : vp p x = 0 :=
  padicValNat.eq_zero_of_not_dvd h

theorem unitPart_of_vp {p : ℕ} {x : ℤ} (h : vp p x = 0) : unitPart p x = x := by
  unfold unitPart; rw [h, pow_zero, Int.ediv_one]

theorem vp_neg_one (p : ℕ) : vp p (-1) = 0 := by simp [vp]

theorem unitPart_neg_one (p : ℕ) : unitPart p (-1) = -1 := unitPart_of_vp (vp_neg_one p)

theorem vp_natCast_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ≠ q) :
    vp p (q : ℤ) = 0 :=
  vp_eq_zero (by rw [Int.natAbs_natCast]; exact fun d => h ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))

theorem vp_self {p : ℕ} (hp : p.Prime) : vp p (p : ℤ) = 1 := by
  have := Fact.mk hp
  simp [vp]

theorem unitPart_self {p : ℕ} (hp : p.Prime) : unitPart p (p : ℤ) = 1 := by
  unfold unitPart; rw [vp_self hp, pow_one]; exact Int.ediv_self (by exact_mod_cast hp.ne_zero)

-- ### Units at 2

theorem eight_dvd {u : ℤ} (hu : u % 2 = 1) : (8 : ℤ) ∣ u ^ 2 - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
  obtain ⟨m, hm⟩ := Int.even_mul_succ_self k
  exact ⟨m, by linear_combination 4 * hm⟩

theorem epsU_mul {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1) :
    epsU (u * v) = epsU u + epsU v + 2 * (epsU u * epsU v) := by
  obtain ⟨k, rfl⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, v = 2 * l + 1 := ⟨v / 2, by omega⟩
  have e1 : epsU (2 * k + 1) = k := by unfold epsU; omega
  have e2 : epsU (2 * l + 1) = l := by unfold epsU; omega
  have e3 : epsU ((2 * k + 1) * (2 * l + 1)) = k + l + 2 * (k * l) := by
    unfold epsU
    rw [show (2 * k + 1) * (2 * l + 1) - 1 = 2 * (k + l + 2 * (k * l)) by ring,
      Int.mul_ediv_cancel_left _ (by norm_num)]
  rw [e1, e2, e3]

theorem omgU_mul {u v : ℤ} (hu : u % 2 = 1) (hv : v % 2 = 1) :
    omgU (u * v) = omgU u + omgU v + 8 * (omgU u * omgU v) := by
  have h1 : 8 * omgU u = u ^ 2 - 1 := Int.mul_ediv_cancel' (eight_dvd hu)
  have h2 : 8 * omgU v = v ^ 2 - 1 := Int.mul_ediv_cancel' (eight_dvd hv)
  have huv : (u * v) % 2 = 1 := by rw [Int.mul_emod, hu, hv]; norm_num
  have h3 : 8 * omgU (u * v) = (u * v) ^ 2 - 1 := Int.mul_ediv_cancel' (eight_dvd huv)
  have h : 8 * omgU (u * v) = 8 * (omgU u + omgU v + 8 * (omgU u * omgU v)) := by
    linear_combination h3 - v ^ 2 * h1 - (8 * omgU u + 1) * h2
  exact mul_left_cancel₀ (by norm_num) h

theorem epsU_neg_one : epsU (-1) = -1 := by decide
theorem epsU_one : epsU 1 = 0 := by decide
theorem omgU_neg_one : omgU (-1) = 0 := by decide
theorem omgU_one : omgU 1 = 0 := by decide

theorem sgnZ_epsU {q : ℕ} (hq : q % 2 = 1) : sgnZ (epsU q) = ZMod.χ₄ q := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]; unfold sgnZ epsU; split_ifs <;> omega

theorem sgnZ_omgU {q : ℕ} (hq : q % 2 = 1) : sgnZ (omgU q) = ZMod.χ₈ q := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight]
  have hu : (q : ℤ) % 2 = 1 := by omega
  have h8 : 8 * omgU q = (q : ℤ) ^ 2 - 1 := Int.mul_ediv_cancel' (eight_dvd hu)
  obtain ⟨M, R, hMR, hR0, hR8⟩ : ∃ M R : ℤ, (q : ℤ) = 8 * M + R ∧ 0 ≤ R ∧ R < 8 :=
    ⟨(q : ℤ) / 8, (q : ℤ) % 8, by omega, Int.emod_nonneg _ (by norm_num),
      Int.emod_lt_of_pos _ (by norm_num)⟩
  obtain ⟨MM, hMM⟩ : ∃ MM, MM = M * M := ⟨_, rfl⟩
  have e : 8 * omgU q = 64 * MM + 16 * M * R + R * R - 1 := by rw [h8, hMR, hMM]; ring
  clear hMM h8
  unfold sgnZ
  interval_cases R <;> split_ifs <;> omega

theorem sgnZ_epsU_mul {q r : ℕ} (hq : q % 2 = 1) (hr : r % 2 = 1) :
    sgnZ (epsU q * epsU r) = (-1) ^ (q / 2 * (r / 2)) := by
  have e1 : epsU q = ((q / 2 : ℕ) : ℤ) := by unfold epsU; omega
  have e2 : epsU r = ((r / 2 : ℕ) : ℤ) := by unfold epsU; omega
  rw [e1, e2, ← Nat.cast_mul, sgnZ_natCast]

theorem chi4_sq {q : ℕ} (hq : q % 2 = 1) : ZMod.χ₄ (q : ZMod 4) * ZMod.χ₄ (q : ZMod 4) = 1 := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> omega

theorem chi8_sq {q : ℕ} (hq : q % 2 = 1) : ZMod.χ₈ (q : ZMod 8) * ZMod.χ₈ (q : ZMod 8) = 1 := by
  rw [ZMod.χ₈_nat_eq_if_mod_eight]; split_ifs <;> omega

-- ### The Euler criterion as a Legendre symbol

theorem legE_eq {p : ℕ} [Fact p.Prime] (h2 : p ≠ 2) {w : ℤ} (hw : (w : ZMod p) ≠ 0) :
    legE p w = legendreSym p w := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left h2
  have hp1 := hp.one_lt
  have hk : (p - 1) / 2 = p / 2 := by omega
  have hcast : (((w % (p : ℤ)) ^ ((p - 1) / 2) % (p : ℤ) : ℤ) : ZMod p) =
      (w : ZMod p) ^ (p / 2) := by
    rw [ZMod.intCast_mod, Int.cast_pow, ZMod.intCast_mod, hk]
  have h1p : (1 : ℤ) % (p : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp1)
  have key : (w % (p : ℤ)) ^ ((p - 1) / 2) % (p : ℤ) = 1 ↔ (w : ZMod p) ^ (p / 2) = 1 := by
    constructor
    · intro h; rw [← hcast, h, Int.cast_one]
    · intro h
      have h' : (((w % (p : ℤ)) ^ ((p - 1) / 2) % (p : ℤ) : ℤ) : ZMod p) = ((1 : ℤ) : ZMod p) := by
        rw [hcast, h, Int.cast_one]
      rw [ZMod.intCast_eq_intCast_iff', Int.emod_emod, h1p] at h'
      exact h'
  have hpow := legendreSym.eq_pow p w
  unfold legE
  rcases legendreSym.eq_one_or_neg_one p hw with h | h
  · rw [h] at hpow ⊢
    rw [if_pos (key.mpr (by rw [← hpow]; simp))]
  · rw [h] at hpow ⊢
    rw [if_neg]
    intro hc
    rw [key.mp hc] at hpow
    have : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
    exact ZMod.neg_one_ne_one (by simpa using hpow)

theorem legE_one {p : ℕ} (hp : 1 < p) : legE p 1 = 1 := by
  have h1p : (1 : ℤ) % (p : ℤ) = 1 := Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp)
  unfold legE; rw [h1p, one_pow, h1p, if_pos rfl]

theorem natCast_ne_zero_zmod {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (h : q ≠ r) :
    ((r : ℤ) : ZMod q) ≠ 0 := by
  have := Fact.mk hq
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.ofNat_dvd_left, Int.natAbs_natCast]
  exact fun d => h ((Nat.prime_dvd_prime_iff_eq hq hr).mp d)

-- ### Symmetry and multiplicativity

theorem hf_comm (p : ℕ) (x y : ℤ) : hf p x y = hf p y x := by
  by_cases h : p = 2
  · subst h; rw [hf_two, hf_two]; congr 1; ring
  · rw [hf_odd h, hf_odd h, Nat.mul_comm (vp p x) (vp p y)]; ring

theorem hf_mul_left {p : ℕ} (hp : p.Prime) {x₁ x₂ y : ℤ} (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0)
    (hy : y ≠ 0) : hf p (x₁ * x₂) y = hf p x₁ y * hf p x₂ y := by
  by_cases h2 : p = 2
  · subst h2
    rw [hf_two, hf_two, hf_two, ← sgnZ_add, vp_mul Nat.prime_two h₁ h₂,
      unitPart_mul Nat.prime_two h₁ h₂, epsU_mul (unit_odd h₁) (unit_odd h₂),
      omgU_mul (unit_odd h₁) (unit_odd h₂)]
    apply sgnZ_congr
    exact ⟨epsU (unitPart 2 x₁) * epsU (unitPart 2 x₂) * epsU (unitPart 2 y) +
      4 * (vp 2 y : ℤ) * (omgU (unitPart 2 x₁) * omgU (unitPart 2 x₂)), by push_cast; ring⟩
  · have := Fact.mk hp
    rw [hf_odd h2, hf_odd h2, hf_odd h2,
      legE_eq h2 (unit_ne_zero hp (mul_ne_zero h₁ h₂)),
      legE_eq h2 (unit_ne_zero hp h₁), legE_eq h2 (unit_ne_zero hp h₂),
      legE_eq h2 (unit_ne_zero hp hy), vp_mul hp h₁ h₂, unitPart_mul hp h₁ h₂]
    rw [legendreSym.mul, add_mul, add_mul, Nat.cast_add, sgnZ_add, mul_pow, pow_add]
    ring

theorem hf_eq_one_or (p : ℕ) (x y : ℤ) : hf p x y = 1 ∨ hf p x y = -1 := by
  have pm : ∀ a b : ℤ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (a * b = 1 ∨ a * b = -1) := by
    rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  have pw : ∀ (a : ℤ) (n : ℕ), (a = 1 ∨ a = -1) → (a ^ n = 1 ∨ a ^ n = -1) := by
    rintro a n (rfl | rfl)
    · simp
    · exact neg_one_pow_eq_or ℤ n
  by_cases h : p = 2
  · subst h; rw [hf_two]; exact sgnZ_eq_one_or _
  · rw [hf_odd h]
    exact pm _ _ (pm _ _ (sgnZ_eq_one_or _) (pw _ _ (legE_eq_one_or _ _)))
      (pw _ _ (legE_eq_one_or _ _))

theorem hf_units {p : ℕ} (h2 : p ≠ 2) {x y : ℤ} (hx : vp p x = 0) (hy : vp p y = 0) :
    hf p x y = 1 := by
  rw [hf_odd h2, hx, hy]; simp [sgnZ]

-- ### The real factor

def infSign (x y : ℤ) : ℤ := if x < 0 ∧ y < 0 then -1 else 1

theorem infSign_comm (x y : ℤ) : infSign x y = infSign y x := by
  unfold infSign; by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp [hx, hy]

theorem infSign_pos_right {x y : ℤ} (hy : 0 < y) : infSign x y = 1 := by
  unfold infSign; rw [if_neg]; exact fun h => absurd h.2 (not_lt.mpr hy.le)

theorem infSign_mul_left {x₁ x₂ : ℤ} (y : ℤ) (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) :
    infSign (x₁ * x₂) y = infSign x₁ y * infSign x₂ y := by
  unfold infSign
  by_cases c : y < 0
  · simp only [c, and_true]
    rcases lt_or_gt_of_ne h₁ with a | a <;> rcases lt_or_gt_of_ne h₂ with b | b
    · rw [if_neg (mul_pos_of_neg_of_neg a b).not_gt, if_pos a, if_pos b]; norm_num
    · rw [if_pos (mul_neg_of_neg_of_pos a b), if_pos a, if_neg b.not_gt]; norm_num
    · rw [if_pos (mul_neg_of_pos_of_neg a b), if_neg a.not_gt, if_pos b]; norm_num
    · rw [if_neg (mul_pos a b).not_gt, if_neg a.not_gt, if_neg b.not_gt]; norm_num
  · simp [c]

-- ### Reduction to generators

def Good (S : Finset ℕ) (x y : ℤ) : Prop :=
  2 ∈ S ∧ (∀ p : ℕ, p.Prime → p ∣ x.natAbs * y.natAbs → p ∈ S) ∧ ∀ p ∈ S, p.Prime

def Recip (x y : ℤ) : Prop := ∀ S, Good S x y → ∏ p ∈ S, hf p x y = infSign x y

theorem prod_reduce {S T : Finset ℕ} {x y : ℤ} (hT : T ⊆ S)
    (h : ∀ p ∈ S, p ∉ T → p ≠ 2 ∧ vp p x = 0 ∧ vp p y = 0) :
    ∏ p ∈ S, hf p x y = ∏ p ∈ T, hf p x y :=
  (Finset.prod_subset hT fun p hp hn => by
    obtain ⟨h2, hx, hy⟩ := h p hp hn
    exact hf_units h2 hx hy).symm

theorem recip_mul_left {x₁ x₂ y : ℤ} (h₁ : x₁ ≠ 0) (h₂ : x₂ ≠ 0) (hy : y ≠ 0)
    (r₁ : Recip x₁ y) (r₂ : Recip x₂ y) : Recip (x₁ * x₂) y := by
  rintro S ⟨h2, hS, hpr⟩
  have good : ∀ x : ℤ, x.natAbs ∣ (x₁ * x₂).natAbs → Good S x y := fun x hx =>
    ⟨h2, fun p hp hd => hS p hp (hd.trans (mul_dvd_mul_right hx _)), hpr⟩
  rw [Finset.prod_congr rfl (fun p hp => hf_mul_left (hpr p hp) h₁ h₂ hy),
    Finset.prod_mul_distrib,
    r₁ S (good x₁ (by rw [Int.natAbs_mul]; exact dvd_mul_right _ _)),
    r₂ S (good x₂ (by rw [Int.natAbs_mul]; exact dvd_mul_left _ _)), infSign_mul_left y h₁ h₂]

theorem recip_comm {x y : ℤ} (r : Recip x y) : Recip y x := by
  rintro S ⟨h2, hS, hpr⟩
  rw [Finset.prod_congr rfl (fun p _ => hf_comm p y x), infSign_comm]
  exact r S ⟨h2, fun p hp hd => hS p hp (by rwa [Nat.mul_comm]), hpr⟩

theorem int_induction {P : ℤ → Prop} (neg : P (-1)) (prime : ∀ q : ℕ, q.Prime → P q)
    (mul : ∀ a b : ℤ, a ≠ 0 → b ≠ 0 → P a → P b → P (a * b)) : ∀ x : ℤ, x ≠ 0 → P x := by
  have one : P 1 := by simpa using mul (-1) (-1) (by norm_num) (by norm_num) neg neg
  have nat : ∀ n : ℕ, n ≠ 0 → P n := by
    intro n
    induction n using Nat.recOnMul with
    | zero => intro h; exact absurd rfl h
    | one => intro _; simpa using one
    | prime p hp => intro _; exact prime p hp
    | mul a b ha hb =>
      intro h
      have ha0 : a ≠ 0 := left_ne_zero_of_mul h
      have hb0 : b ≠ 0 := right_ne_zero_of_mul h
      push_cast
      exact mul a b (by exact_mod_cast ha0) (by exact_mod_cast hb0) (ha ha0) (hb hb0)
  intro x hx
  have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx
  rcases Int.natAbs_eq x with h | h
  · rw [h]; exact nat _ hn
  · rw [h, neg_eq_neg_one_mul]
    exact mul _ _ (by norm_num) (by exact_mod_cast hn) neg (nat _ hn)

-- ### Generators

theorem prod_two {S : Finset ℕ} {x y : ℤ} (h2 : 2 ∈ S) (hpr : ∀ p ∈ S, p.Prime)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → vp p x = 0 ∧ vp p y = 0) :
    ∏ p ∈ S, hf p x y = hf 2 x y := by
  have hT : ({2} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr h2
  have hout : ∀ p ∈ S, p ∉ ({2} : Finset ℕ) → p ≠ 2 ∧ vp p x = 0 ∧ vp p y = 0 := by
    intro p hp hn
    rw [Finset.mem_singleton] at hn
    exact ⟨hn, h p (hpr p hp) hn⟩
  rw [prod_reduce hT hout, Finset.prod_singleton]

theorem prod_two_q {S : Finset ℕ} {q : ℕ} {x y : ℤ} (h2 : 2 ∈ S) (hqS : q ∈ S) (hq2 : q ≠ 2)
    (hpr : ∀ p ∈ S, p.Prime)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ q → vp p x = 0 ∧ vp p y = 0) :
    ∏ p ∈ S, hf p x y = hf 2 x y * hf q x y := by
  have hT : ({2, q} : Finset ℕ) ⊆ S := by
    intro p hp
    rw [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption
  have hout : ∀ p ∈ S, p ∉ ({2, q} : Finset ℕ) → p ≠ 2 ∧ vp p x = 0 ∧ vp p y = 0 := by
    intro p hp hn
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    exact ⟨hn.1, h p (hpr p hp) hn.1 hn.2⟩
  rw [prod_reduce hT hout, Finset.prod_pair (Ne.symm hq2)]

theorem prod_two_q_r {S : Finset ℕ} {q r : ℕ} {x y : ℤ} (h2 : 2 ∈ S) (hqS : q ∈ S)
    (hrS : r ∈ S) (hq2 : q ≠ 2) (hr2 : r ≠ 2) (hqr : q ≠ r) (hpr : ∀ p ∈ S, p.Prime)
    (h : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ q → p ≠ r → vp p x = 0 ∧ vp p y = 0) :
    ∏ p ∈ S, hf p x y = hf 2 x y * (hf q x y * hf r x y) := by
  have hT : ({2, q, r} : Finset ℕ) ⊆ S := by
    intro p hp
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  have hout : ∀ p ∈ S, p ∉ ({2, q, r} : Finset ℕ) → p ≠ 2 ∧ vp p x = 0 ∧ vp p y = 0 := by
    intro p hp hn
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or] at hn
    exact ⟨hn.1, h p (hpr p hp) hn.1 hn.2.1 hn.2.2⟩
  have h2qr : 2 ∉ ({q, r} : Finset ℕ) := by
    rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hq2, Ne.symm hr2⟩
  rw [prod_reduce hT hout, Finset.prod_insert h2qr, Finset.prod_pair hqr]

theorem rec_nn : Recip (-1) (-1) := by
  rintro S ⟨h2, -, hpr⟩
  rw [prod_two h2 hpr (fun p _ _ => ⟨vp_neg_one p, vp_neg_one p⟩), hf_two, vp_neg_one,
    unitPart_neg_one]
  decide

theorem rec_n2 : Recip (-1) ((2 : ℕ) : ℤ) := by
  rintro S ⟨h2, -, hpr⟩
  rw [prod_two h2 hpr (fun p hp hp2 => ⟨vp_neg_one p, vp_natCast_prime hp Nat.prime_two hp2⟩),
    hf_two, vp_neg_one, unitPart_neg_one, vp_self Nat.prime_two, unitPart_self Nat.prime_two]
  decide

theorem rec_nq {q : ℕ} (hq : q.Prime) (hodd : q % 2 = 1) : Recip (-1) q := by
  rintro S ⟨h2, hS, hpr⟩
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by omega
  have hqS : q ∈ S := hS q hq (by simp)
  have h2q : vp 2 (q : ℤ) = 0 := vp_natCast_prime Nat.prime_two hq (Ne.symm hq2)
  rw [prod_two_q h2 hqS hq2 hpr (fun p hp _ hpq => ⟨vp_neg_one p, vp_natCast_prime hp hq hpq⟩),
    hf_two, hf_odd hq2]
  simp only [vp_neg_one, unitPart_neg_one, h2q, unitPart_of_vp h2q, vp_self hq, unitPart_self hq]
  rw [legE_eq hq2 (w := -1) (by simp), legendreSym.at_neg_one hq2, epsU_neg_one,
    infSign_pos_right (by exact_mod_cast hq.pos)]
  simp only [Nat.cast_zero, zero_mul, add_zero, pow_one, pow_zero, mul_one,
    neg_one_mul, sgnZ_neg, sgnZ_zero, one_mul]
  rw [sgnZ_epsU hodd, chi4_sq hodd]

theorem rec_22 : Recip ((2 : ℕ) : ℤ) ((2 : ℕ) : ℤ) := by
  rintro S ⟨h2, -, hpr⟩
  rw [prod_two h2 hpr (fun p hp hp2 => ⟨vp_natCast_prime hp Nat.prime_two hp2,
      vp_natCast_prime hp Nat.prime_two hp2⟩),
    hf_two, vp_self Nat.prime_two, unitPart_self Nat.prime_two]
  decide

theorem rec_2q {q : ℕ} (hq : q.Prime) (hodd : q % 2 = 1) : Recip ((2 : ℕ) : ℤ) q := by
  rintro S ⟨h2, hS, hpr⟩
  have := Fact.mk hq
  have hq2 : q ≠ 2 := by omega
  have hqS : q ∈ S := hS q hq (by simp)
  have h2q : vp 2 (q : ℤ) = 0 := vp_natCast_prime Nat.prime_two hq (Ne.symm hq2)
  have hq2' : vp q ((2 : ℕ) : ℤ) = 0 := vp_natCast_prime hq Nat.prime_two hq2
  rw [prod_two_q h2 hqS hq2 hpr (fun p hp hp2 hpq =>
      ⟨vp_natCast_prime hp Nat.prime_two hp2, vp_natCast_prime hp hq hpq⟩),
    hf_two, hf_odd hq2]
  simp only [vp_self Nat.prime_two, unitPart_self Nat.prime_two, h2q, unitPart_of_vp h2q,
    hq2', unitPart_of_vp hq2', vp_self hq, unitPart_self hq]
  rw [legE_eq hq2 (w := ((2 : ℕ) : ℤ)) (natCast_ne_zero_zmod hq Nat.prime_two hq2),
    show ((2 : ℕ) : ℤ) = 2 by norm_num, legendreSym.at_two hq2, epsU_one, omgU_one,
    infSign_pos_right (by exact_mod_cast hq.pos)]
  simp only [Nat.cast_zero, Nat.cast_one, zero_mul, mul_zero, add_zero, zero_add, one_mul,
    pow_one, pow_zero, mul_one, sgnZ_zero]
  rw [sgnZ_omgU hodd, chi8_sq hodd]

theorem rec_qq {q : ℕ} (hq : q.Prime) (hodd : q % 2 = 1) : Recip q q := by
  rintro S ⟨h2, hS, hpr⟩
  have hq2 : q ≠ 2 := by omega
  have hqS : q ∈ S := hS q hq (by simp)
  have h2q : vp 2 (q : ℤ) = 0 := vp_natCast_prime Nat.prime_two hq (Ne.symm hq2)
  rw [prod_two_q h2 hqS hq2 hpr (fun p hp _ hpq =>
      ⟨vp_natCast_prime hp hq hpq, vp_natCast_prime hp hq hpq⟩),
    hf_two, hf_odd hq2]
  simp only [h2q, unitPart_of_vp h2q, vp_self hq, unitPart_self hq, legE_one hq.one_lt]
  rw [infSign_pos_right (by exact_mod_cast hq.pos)]
  simp only [Nat.cast_zero, zero_mul, add_zero, one_mul, one_pow, mul_one, sgnZ_mul_self]
  have e : epsU q = (((q - 1) / 2 : ℕ) : ℤ) := by unfold epsU; omega
  rw [e, sgnZ_sq]

theorem rec_qr {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hqo : q % 2 = 1) (hro : r % 2 = 1)
    (hqr : q ≠ r) : Recip q r := by
  rintro S ⟨h2, hS, hpr⟩
  have := Fact.mk hq
  have := Fact.mk hr
  have hq2 : q ≠ 2 := by omega
  have hr2 : r ≠ 2 := by omega
  have hqS : q ∈ S := hS q hq (by simp)
  have hrS : r ∈ S := hS r hr (by simp)
  have h2q : vp 2 (q : ℤ) = 0 := vp_natCast_prime Nat.prime_two hq (Ne.symm hq2)
  have h2r : vp 2 (r : ℤ) = 0 := vp_natCast_prime Nat.prime_two hr (Ne.symm hr2)
  have hqr' : vp q (r : ℤ) = 0 := vp_natCast_prime hq hr hqr
  have hrq' : vp r (q : ℤ) = 0 := vp_natCast_prime hr hq (Ne.symm hqr)
  rw [prod_two_q_r h2 hqS hrS hq2 hr2 hqr hpr (fun p hp _ hpq hpr' =>
      ⟨vp_natCast_prime hp hq hpq, vp_natCast_prime hp hr hpr'⟩),
    hf_two, hf_odd hq2, hf_odd hr2]
  simp only [h2q, unitPart_of_vp h2q, h2r, unitPart_of_vp h2r, hqr', unitPart_of_vp hqr',
    hrq', unitPart_of_vp hrq', vp_self hq, unitPart_self hq, vp_self hr, unitPart_self hr]
  rw [legE_eq hq2 (w := (r : ℤ)) (natCast_ne_zero_zmod hq hr hqr),
    legE_eq hr2 (w := (q : ℤ)) (natCast_ne_zero_zmod hr hq (Ne.symm hqr)),
    infSign_pos_right (by exact_mod_cast hr.pos)]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, pow_one, pow_zero, mul_one, one_mul,
    sgnZ_zero]
  rw [sgnZ_epsU_mul hqo hro]
  have qr := legendreSym.quadratic_reciprocity hq2 hr2 hqr
  rw [mul_comm (legendreSym q (r : ℤ)), qr]
  rcases neg_one_pow_eq_or ℤ (q / 2 * (r / 2)) with h | h <;> rw [h] <;> norm_num

theorem rec_pp {q r : ℕ} (hq : q.Prime) (hr : r.Prime) : Recip q r := by
  rcases hq.eq_two_or_odd with rfl | hq'
  · rcases hr.eq_two_or_odd with rfl | hr'
    · exact rec_22
    · exact rec_2q hr hr'
  · rcases hr.eq_two_or_odd with rfl | hr'
    · exact recip_comm (rec_2q hq hq')
    · by_cases h : q = r
      · subst h; exact rec_qq hq hq'
      · exact rec_qr hq hr hq' hr' h

theorem rec_np {q : ℕ} (hq : q.Prime) : Recip (-1) q := by
  rcases hq.eq_two_or_odd with rfl | hq'
  · exact rec_n2
  · exact rec_nq hq hq'

theorem recip_all {x y : ℤ} (hx : x ≠ 0) (hy : y ≠ 0) : Recip x y := by
  have neg_all : ∀ y : ℤ, y ≠ 0 → Recip (-1) y :=
    int_induction (P := Recip (-1)) rec_nn (fun q hq => rec_np hq)
      (fun a b ha hb ra rb => recip_comm
        (recip_mul_left ha hb (by norm_num) (recip_comm ra) (recip_comm rb)))
  have prime_all : ∀ q : ℕ, q.Prime → ∀ y : ℤ, y ≠ 0 → Recip q y := fun q hq =>
    int_induction (P := Recip q) (recip_comm (rec_np hq)) (fun r hr => rec_pp hq hr)
      (fun a b ha hb ra rb => recip_comm
        (recip_mul_left ha hb (by exact_mod_cast hq.ne_zero) (recip_comm ra) (recip_comm rb)))
  exact int_induction (P := fun x => ∀ y : ℤ, y ≠ 0 → Recip x y) neg_all prime_all
    (fun a b ha hb ra rb y hy => recip_mul_left ha hb hy (ra y hy) (rb y hy)) x hx y hy

end Hilbert

open Hilbert

/-- **Rational Hilbert reciprocity** for the arithmetic formula: over any finite set of primes
containing 2 and every prime divisor of `x*y`, the finite local factors multiply to the real
factor, which is `-1` exactly when both arguments are negative. -/
theorem hilbert_reciprocity (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (S : Finset ℕ) (h2 : 2 ∈ S)
    (hS : ∀ p : ℕ, p.Prime → p ∣ x.natAbs * y.natAbs → p ∈ S)
    (hprime : ∀ p ∈ S, Nat.Prime p) :
    (∏ p ∈ S, hilbertFormula p x y) = (if x < 0 ∧ y < 0 then (-1 : ℤ) else 1) :=
  recip_all hx hy S ⟨h2, hS, hprime⟩

/-- Outside 2 and the primes dividing both arguments every local factor is 1. -/
theorem hilbertFormula_outside {p : ℕ} (h2 : p ≠ 2) {x y : ℤ} (hx : ¬ p ∣ x.natAbs)
    (hy : ¬ p ∣ y.natAbs) : hilbertFormula p x y = 1 :=
  hf_units h2 (vp_eq_zero hx) (vp_eq_zero hy)

theorem hilbertFormula_comm (p : ℕ) (x y : ℤ) : hilbertFormula p x y = hilbertFormula p y x :=
  hf_comm p x y

theorem hilbertFormula_mul_left {p : ℕ} (hp : p.Prime) {x₁ x₂ y : ℤ} (h₁ : x₁ ≠ 0)
    (h₂ : x₂ ≠ 0) (hy : y ≠ 0) :
    hilbertFormula p (x₁ * x₂) y = hilbertFormula p x₁ y * hilbertFormula p x₂ y :=
  hf_mul_left hp h₁ h₂ hy

theorem hilbertFormula_mul_right {p : ℕ} (hp : p.Prime) {x y₁ y₂ : ℤ} (hx : x ≠ 0)
    (h₁ : y₁ ≠ 0) (h₂ : y₂ ≠ 0) :
    hilbertFormula p x (y₁ * y₂) = hilbertFormula p x y₁ * hilbertFormula p x y₂ := by
  rw [hilbertFormula_comm, hilbertFormula_mul_left hp h₁ h₂ hx, hilbertFormula_comm p y₁,
    hilbertFormula_comm p y₂]

theorem hilbertFormula_eq_one_or (p : ℕ) (x y : ℤ) :
    hilbertFormula p x y = 1 ∨ hilbertFormula p x y = -1 :=
  hf_eq_one_or p x y

#print axioms hilbert_reciprocity
#print axioms hilbertFormula_outside
#print axioms hilbertFormula_comm
#print axioms hilbertFormula_mul_left
#print axioms hilbertFormula_mul_right
#print axioms hilbertFormula_eq_one_or

end MagicSquareCorner5544
