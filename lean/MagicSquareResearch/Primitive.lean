import MagicSquareResearch.Center
import Mathlib.Data.ZMod.Basic

/-! Primitive normalization for the centered normal form. The underlying
primitive reduction and parity condition are classical. -/

namespace MagicSquareCenter

/-- No natural prime divides every entry of the integer grid. -/
def Primitive (g : Fin 3 → Fin 3 → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ ∀ i j, (p : ℤ) ∣ g i j

/-- The given root occurs as the center of a positive, distinct square grid
in the normal form for all eight magic lines. -/
def AdmissibleCenter (e : ℕ) : Prop :=
  ∃ a b : ℤ, 0 < e ∧ (grid ((e : ℤ)^2) a b).Injective2 ∧
    ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)

private theorem prime_dvd_root {p n : ℕ} (hp : p.Prime)
    (h : (p : ℤ) ∣ (n : ℤ)^2) : p ∣ n := by
  have hn : p ∣ n^2 := by exact_mod_cast h
  rw [pow_two] at hn
  exact (hp.dvd_mul.mp hn).elim id id

/-- For square-valued grids, primitivity can equivalently be tested on their
natural square roots. -/
theorem primitive_iff_no_common_prime_root {g : Fin 3 → Fin 3 → ℤ}
    (hsq : ∀ i j, PositiveSquare (g i j)) :
    Primitive g ↔ ∀ p : ℕ, p.Prime →
      ¬ ∀ i j, ∃ n : ℕ, p ∣ n ∧ g i j = (n : ℤ)^2 := by
  constructor
  · intro h p hp hroots
    apply h p hp
    intro i j
    obtain ⟨n, hn, hval⟩ := hroots i j
    rw [hval, pow_two]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hn) _
  · intro h p hp hentries
    apply h p hp
    intro i j
    obtain ⟨_, n, hn⟩ := hsq i j
    exact ⟨n, prime_dvd_root hp (by simpa only [hn] using hentries i j), hn⟩

private theorem scale_grid (k m a b : ℤ) (i j : Fin 3) :
    grid (k*m) (k*a) (k*b) i j = k * grid m a b i j := by
  fin_cases i <;> fin_cases j <;> simp [grid] <;> ring

/-- A common prime in the entries can be removed by dividing every entry by
its square. The resulting grid remains in the eight-line normal form. -/
theorem centered_divide_prime {p e : ℕ} {a b : ℤ}
    (hp : p.Prime) (he : 0 < e)
    (hinj : (grid ((e : ℤ)^2) a b).Injective2)
    (hsq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j))
    (hdiv : ∀ i j, (p : ℤ) ∣ grid ((e : ℤ)^2) a b i j) :
    ∃ (e' : ℕ) (a' b' : ℤ), e = p * e' ∧ 0 < e' ∧ e' < e ∧
      (grid ((e' : ℤ)^2) a' b').Injective2 ∧
      (∀ i j, PositiveSquare (grid ((e' : ℤ)^2) a' b' i j)) ∧
      (∀ i j, grid ((e : ℤ)^2) a b i j =
        (p : ℤ)^2 * grid ((e' : ℤ)^2) a' b' i j) := by
  have hdiv_e : p ∣ e := prime_dvd_root hp (by simpa [grid] using hdiv 1 1)
  obtain ⟨e', he_eq⟩ := hdiv_e
  have he' : 0 < e' := by
    by_contra! h
    have hzero : e' = 0 := by omega
    simp [he_eq, hzero] at he
  have hlt : e' < e := by
    rw [he_eq]
    exact lt_of_lt_of_le (by omega : e' < 2 * e') (Nat.mul_le_mul_right e' hp.two_le)
  have he_sq : (e : ℤ)^2 = (p : ℤ)^2 * (e' : ℤ)^2 := by
    rw [he_eq]
    push_cast
    ring
  have divide_cell (i j : Fin 3) :
      ∃ n : ℕ, 0 < n ∧ grid ((e : ℤ)^2) a b i j = (p : ℤ)^2 * (n : ℤ)^2 := by
    obtain ⟨hz, x, hx⟩ := hsq i j
    have hpx : p ∣ x := prime_dvd_root hp (by simpa only [hx] using hdiv i j)
    obtain ⟨n, hn⟩ := hpx
    have hnpos : 0 < n := by
      by_contra! h
      have hzero : n = 0 := by omega
      simp [hx, hn, hzero] at hz
    refine ⟨n, hnpos, ?_⟩
    rw [hx, hn]
    push_cast
    ring
  obtain ⟨x, _, hx⟩ := divide_cell 0 0
  obtain ⟨y, _, hy⟩ := divide_cell 0 2
  let a' : ℤ := (x : ℤ)^2 - (e' : ℤ)^2
  let b' : ℤ := (y : ℤ)^2 - (e' : ℤ)^2
  have ha : a = (p : ℤ)^2 * a' := by
    have h : (e : ℤ)^2 + a = (p : ℤ)^2 * (x : ℤ)^2 := by simpa [grid] using hx
    rw [he_sq] at h
    dsimp [a']
    linear_combination h
  have hb : b = (p : ℤ)^2 * b' := by
    have h : (e : ℤ)^2 + b = (p : ℤ)^2 * (y : ℤ)^2 := by simpa [grid] using hy
    rw [he_sq] at h
    dsimp [b']
    linear_combination h
  have hscale (i j : Fin 3) : grid ((e : ℤ)^2) a b i j =
      (p : ℤ)^2 * grid ((e' : ℤ)^2) a' b' i j := by
    rw [he_sq, ha, hb]
    exact scale_grid _ _ _ _ _ _
  refine ⟨e', a', b', he_eq, he', hlt, ?_, ?_, hscale⟩
  · intro i k j l eq
    apply hinj
    rw [hscale, hscale, eq]
  · intro i j
    obtain ⟨n, hn, hcell⟩ := divide_cell i j
    have hp0 : (p : ℤ)^2 ≠ 0 := by
      have hp_pos : 0 < p := hp.pos
      positivity
    have hnew : grid ((e' : ℤ)^2) a' b' i j = (n : ℤ)^2 :=
      mul_left_cancel₀ hp0 ((hscale i j).symm.trans hcell)
    exact ⟨by rw [hnew]; positivity, n, hnew⟩

/-- A square with least possible center root is primitive. -/
theorem exists_minimal_primitive_centered (h : Centered) :
    ∃ (e : ℕ) (a b : ℤ), 0 < e ∧
      (grid ((e : ℤ)^2) a b).Injective2 ∧
      (∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) ∧
      Primitive (grid ((e : ℤ)^2) a b) ∧
      ∀ e', AdmissibleCenter e' → e ≤ e' := by
  classical
  have hex : ∃ e, AdmissibleCenter e := h
  let e := Nat.find hex
  obtain ⟨a, b, he, hinj, hsq⟩ : AdmissibleCenter e := Nat.find_spec hex
  have hmin (e' : ℕ) (h' : AdmissibleCenter e') : e ≤ e' := Nat.find_min' hex h'
  refine ⟨e, a, b, he, hinj, hsq, ?_, hmin⟩
  intro p hp hdiv
  obtain ⟨e', a', b', _, he', hlt, hinj', hsq', _⟩ :=
    centered_divide_prime hp he hinj hsq hdiv
  exact (not_lt_of_ge (hmin e' ⟨a', b', he', hinj', hsq'⟩)) hlt

/-- The official target is equivalent to existence of a minimal primitive
centered witness. -/
theorem official_iff_minimal_primitive_centered :
    (type_of% @MagicSquares.exists_magic_square_squares) ↔
      ∃ (e : ℕ) (a b : ℤ), 0 < e ∧
        (grid ((e : ℤ)^2) a b).Injective2 ∧
        (∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) ∧
        Primitive (grid ((e : ℤ)^2) a b) ∧
        ∀ e', AdmissibleCenter e' → e ≤ e' := by
  rw [official_iff_centered]
  exact ⟨exists_minimal_primitive_centered,
    fun ⟨e, a, b, he, hinj, hsq, _, _⟩ => ⟨e, a, b, he, hinj, hsq⟩⟩

/-- Divisibility of the center root and both corner offsets would give a
common prime divisor of the entire grid. -/
theorem primitive_center_prime_not_dvd_both_offsets {p e : ℕ} {a b : ℤ}
    (hprim : Primitive (grid ((e : ℤ)^2) a b)) (hp : p.Prime) (hpe : p ∣ e) :
    ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b) := by
  rintro ⟨ha, hb⟩
  apply hprim p hp
  have hm : (p : ℤ) ∣ (e : ℤ)^2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left (by exact_mod_cast hpe) _
  obtain ⟨m, hm'⟩ := hm
  obtain ⟨a', ha'⟩ := ha
  obtain ⟨b', hb'⟩ := hb
  intro i j
  refine ⟨grid m a' b' i j, ?_⟩
  rw [hm', ha', hb']
  exact scale_grid _ _ _ _ _ _

private theorem square_pair_mod_four :
    ∀ x y : ZMod 4, x^2 + y^2 = 0 → x^2 = 0 := by
  decide

/-- A primitive centered grid of positive squares has odd center root. -/
theorem primitive_center_odd {e : ℕ} {a b : ℤ}
    (hprim : Primitive (grid ((e : ℤ)^2) a b))
    (hsq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) : Odd e := by
  rw [Nat.odd_iff]
  by_contra hodd
  have heven : 2 ∣ e := by omega
  have hfour : 4 ∣ 2 * e^2 := by
    obtain ⟨k, rfl⟩ := heven
    exact ⟨2 * k^2, by ring⟩
  apply hprim 2 Nat.prime_two
  intro i j
  let opp (k : Fin 3) : Fin 3 := ![2, 1, 0] k
  obtain ⟨_, x, hx⟩ := hsq i j
  obtain ⟨_, y, hy⟩ := hsq (opp i) (opp j)
  have hsum_int : (x : ℤ)^2 + (y : ℤ)^2 = 2 * (e : ℤ)^2 := by
    rw [← hx, ← hy]
    fin_cases i <;> fin_cases j <;> simp [opp, grid] <;> ring
  have hsum : x^2 + y^2 = 2 * e^2 := by exact_mod_cast hsum_int
  have hfour_sum : 4 ∣ x^2 + y^2 := by rwa [hsum]
  have hmod : (x : ZMod 4)^2 + (y : ZMod 4)^2 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow] using
      (ZMod.natCast_eq_zero_iff (x^2 + y^2) 4).mpr hfour_sum
  have hfour_x : 4 ∣ x^2 := (ZMod.natCast_eq_zero_iff (x^2) 4).mp
    (by simpa only [Nat.cast_pow] using square_pair_mod_four _ _ hmod)
  have htwo_x : 2 ∣ x^2 := dvd_trans (by decide : 2 ∣ 4) hfour_x
  rw [hx]
  exact_mod_cast htwo_x

#print axioms primitive_iff_no_common_prime_root
#print axioms centered_divide_prime
#print axioms exists_minimal_primitive_centered
#print axioms official_iff_minimal_primitive_centered
#print axioms primitive_center_prime_not_dvd_both_offsets
#print axioms primitive_center_odd

end MagicSquareCenter
