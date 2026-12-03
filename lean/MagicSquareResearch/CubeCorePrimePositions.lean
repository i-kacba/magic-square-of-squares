import MagicSquareResearch.CubeCoreBoard
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Prime support of the canonical cube core, indexed by its arithmetic layout. -/

namespace MagicSquareCenter.CubeCore

private theorem all_even_of_ap_even {x : Fin 3 → ℕ}
    (ap : (x 0)^2 + (x 2)^2 = 2 * (x 1)^2) (j : Fin 3) (hj : 2 ∣ x j) :
    2 ∣ x 0 ∧ 2 ∣ x 1 ∧ 2 ∣ x 2 := by
  let y (i : Fin 3) : ZMod 4 := x i
  have E : (y 0)^2 + (y 2)^2 = 2 * (y 1)^2 := by
    simpa only [y, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ZMod 4)) ap
  have parity (i : Fin 3) : (y i).val % 2 = 0 ↔ 2 ∣ x i := by
    change ((x i : ZMod 4).val % 2 = 0) ↔ _
    rw [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4),
      Nat.dvd_iff_mod_eq_zero]
  have finite : ∀ a b c : ZMod 4, a^2 + c^2 = 2 * b^2 →
      (a.val % 2 = 0 ∨ b.val % 2 = 0 ∨ c.val % 2 = 0) →
      a.val % 2 = 0 ∧ b.val % 2 = 0 ∧ c.val % 2 = 0 := by decide
  have v := (parity j).mpr hj
  have even := finite (y 0) (y 1) (y 2) E (by
    fin_cases j
    · exact Or.inl v
    · exact Or.inr (Or.inl v)
    · exact Or.inr (Or.inr v))
  exact ⟨(parity 0).mp even.1, (parity 1).mp even.2.1, (parity 2).mp even.2.2⟩

private theorem primitive_ap_prime {x : Fin 3 → ℕ}
    (prim : content x = 1) (ap : (x 0)^2 + (x 2)^2 = 2 * (x 1)^2)
    {p : ℕ} (hp : p.Prime) (j : Fin 3) (hd : p ∣ x j) :
    (j = 1 → p % 8 = 1 ∨ p % 8 = 5) ∧ (j ≠ 1 → p % 8 = 1 ∨ p % 8 = 7) := by
  have not_all : ¬ (p ∣ x 0 ∧ p ∣ x 1 ∧ p ∣ x 2) := by
    rintro ⟨h0, h1, h2⟩
    exact hp.not_dvd_one (prim ▸ Nat.dvd_gcd h0 (Nat.dvd_gcd h1 h2))
  have p2 : p ≠ 2 := by
    rintro rfl
    exact not_all (all_even_of_ap_even ap j hd)
  let _ : Fact p.Prime := ⟨hp⟩
  let y (i : Fin 3) : ZMod p := x i
  have E : (y 0)^2 + (y 2)^2 = 2 * (y 1)^2 := by
    simpa only [y, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
      congrArg (fun n : ℕ => (n : ZMod p)) ap
  have nz0 (i : Fin 3) : y i = 0 ↔ p ∣ x i := ZMod.natCast_eq_zero_iff (x i) p
  have z : y j = 0 := (nz0 j).mpr hd
  have not_zeros (h0 : y 0 = 0) (h1 : y 1 = 0) (h2 : y 2 = 0) : False :=
    not_all ⟨(nz0 0).mp h0, (nz0 1).mp h1, (nz0 2).mp h2⟩
  constructor
  · rintro rfl
    have nz : y 2 ≠ 0 := by
      intro hz
      have h0 : (y 0)^2 = 0 := by simpa [z, hz] using E
      exact not_zeros (by simpa using h0) z hz
    have sum : (y 0)^2 + (y 2)^2 = 0 := by simpa [z] using E
    have S : IsSquare (-1 : ZMod p) := by
      refine (isSquare_iff_exists_sq _).mpr ⟨y 0 / y 2, ?_⟩
      rw [div_pow, eq_div_iff (pow_ne_zero 2 nz)]
      linear_combination -sum
    have h4 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp S
    have odd := Nat.odd_iff.mp (hp.odd_of_ne_two p2)
    omega
  · intro j1
    have endpoint : y 0 = 0 ∨ y 2 = 0 := by
      fin_cases j
      · exact Or.inl z
      · exact (j1 rfl).elim
      · exact Or.inr z
    have nz : y 1 ≠ 0 := by
      intro hz
      rcases endpoint with h0 | h2
      · have h : (y 2)^2 = 0 := by simpa [h0, hz] using E
        exact not_zeros h0 hz (by simpa using h)
      · have h : (y 0)^2 = 0 := by simpa [h2, hz] using E
        exact not_zeros (by simpa using h) hz h2
    have T : ∃ t : ZMod p, t^2 = 2 * (y 1)^2 := by
      rcases endpoint with h0 | h2
      · exact ⟨y 2, by simpa [h0] using E⟩
      · exact ⟨y 0, by simpa [h2] using E⟩
    obtain ⟨t, ht⟩ := T
    have S : IsSquare (2 : ZMod p) := by
      refine (isSquare_iff_exists_sq _).mpr ⟨t / y 1, ?_⟩
      rw [div_pow, eq_div_iff (pow_ne_zero 2 nz), ht]
    exact (ZMod.exists_sq_eq_two_iff p2).mp S

private theorem reduced_ap_prime {x : Fin 3 → ℕ}
    (cp : 0 < content x) (ap : (x 0)^2 + (x 2)^2 = 2 * (x 1)^2)
    {p : ℕ} (hp : p.Prime) (j : Fin 3) (hd : p ∣ x j / content x) :
    (j = 1 → p % 8 = 1 ∨ p % 8 = 5) ∧ (j ≠ 1 → p % 8 = 1 ∨ p % 8 = 7) := by
  let y (i : Fin 3) := x i / content x
  have fac (i : Fin 3) : x i = content x * y i := (Nat.mul_div_cancel' (content_dvd x i)).symm
  have g : content x = content x * content y := by
    change (x 0).gcd ((x 1).gcd (x 2)) = content x * content y
    rw [fac 0, fac 1, fac 2, Nat.gcd_mul_left, Nat.gcd_mul_left]
    rfl
  have prim : content y = 1 :=
    mul_left_cancel₀ cp.ne' (g.symm.trans (mul_one _).symm)
  have E : (x 0 : ℤ)^2 + (x 2 : ℤ)^2 = 2 * (x 1 : ℤ)^2 := by exact_mod_cast ap
  rw [fac 0, fac 1, fac 2] at E
  push_cast at E
  have A : (y 0 : ℤ)^2 + (y 2 : ℤ)^2 = 2 * (y 1 : ℤ)^2 := by
    apply mul_left_cancel₀ (show (content x : ℤ)^2 ≠ 0 by positivity)
    linear_combination E
  exact primitive_ap_prime prim (by exact_mod_cast A) hp j hd

/-- All prime divisors of the residual roots, with indices in the arithmetic
rearrangement given by `position`. Class 5 is confined to the center and
class 7 to the four arithmetic corners. -/
theorem board_core_prime_positions {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (prim : Primitive g)
    (sq : ∀ i j, PositiveSquare (g i j)) (i j : Fin 3) {p : ℕ}
    (hp : p.Prime) (hd : p ∣ residual (root g) i j) :
    p % 8 = 1 ∨ (i = 1 ∧ j = 1 ∧ p % 8 = 5) ∨ (i ≠ 1 ∧ j ≠ 1 ∧ p % 8 = 7) := by
  let h := root g
  let m := g 1 1
  let a := g 0 0 - m
  let b := g 0 2 - m
  have normal : g = grid m a b := ((lines_iff g s).mp lines).2
  have cell (r t : Fin 3) : (h r t : ℤ)^2 = m + axis r * a + axis t * b := by
    change (root g r t : ℤ)^2 = _
    rw [root_sq sq, normal, value_grid]
  have pos (r t : Fin 3) : 0 < h r t := by
    have H := (sq (position r t).1 (position r t).2).1
    change 0 < value g r t at H
    rw [← root_sq sq] at H
    exact Nat.pos_of_ne_zero (fun hz => by
      have hz' : root g r t = 0 := hz
      simp [hz'] at H)
  have rows (r : Fin 3) : (h r 0)^2 + (h r 2)^2 = 2 * (h r 1)^2 := by
    exact_mod_cast (show (h r 0 : ℤ)^2 + (h r 2 : ℤ)^2 = 2 * (h r 1 : ℤ)^2 by
      rw [cell, cell, cell]
      simp [axis]
      ring)
  have cols (t : Fin 3) : (h 0 t)^2 + (h 2 t)^2 = 2 * (h 1 t)^2 := by
    exact_mod_cast (show (h 0 t : ℤ)^2 + (h 2 t : ℤ)^2 = 2 * (h 1 t : ℤ)^2 by
      rw [cell, cell, cell]
      simp [axis]
      ring)
  have disjoint : (row h i).Coprime (col h j) := by
    apply Nat.coprime_of_dvd'
    intro q hq qr qc
    exfalso
    apply prim q hq
    intro r t
    obtain ⟨u, v, eq⟩ := position_surjective r t
    have entry : (h u v : ℤ)^2 = g r t := by simpa only [h, value, eq] using root_sq sq u v
    have D {n : ℕ} (dv : q ∣ n) : (q : ℤ) ∣ (n : ℤ)^2 :=
      dvd_pow (by exact_mod_cast dv) (by decide)
    have E : (h u v : ℤ)^2 = (h i v : ℤ)^2 + (h u j : ℤ)^2 - (h i j : ℤ)^2 := by
      rw [cell, cell, cell, cell]
      ring
    rw [← entry, E]
    exact dvd_sub (dvd_add (D (qr.trans (content_dvd _ v))) (D (qc.trans (content_dvd _ u))))
      (D (qr.trans (content_dvd _ j)))
  have fact : h i j = row h i * col h j * residual h i j :=
    (Nat.mul_div_cancel' (disjoint.mul_dvd_of_dvd_of_dvd (content_dvd _ j) (content_dvd _ i))).symm
  have dr : 0 < row h i := Nat.pos_of_dvd_of_pos (content_dvd _ j) (pos i j)
  have dc : 0 < col h j := Nat.pos_of_dvd_of_pos (content_dvd _ i) (pos i j)
  have reduced_row : h i j / row h i = col h j * residual h i j := by
    rw [fact, mul_assoc, Nat.mul_div_cancel_left _ dr]
  have reduced_col : h i j / col h j = row h i * residual h i j := by
    rw [fact, mul_comm (row h i) (col h j), mul_assoc, Nat.mul_div_cancel_left _ dc]
  have hr := reduced_ap_prime (x := h i) dr (rows i) hp j
    (reduced_row.symm ▸ dvd_mul_of_dvd_right hd (col h j))
  have hc := reduced_ap_prime (x := fun r => h r j) dc (cols j) hp i
    (reduced_col.symm ▸ dvd_mul_of_dvd_right hd (row h i))
  by_cases hi : i = 1 <;> by_cases hj : j = 1
  · exact (hr.1 hj).imp_right (fun h5 => Or.inl ⟨hi, hj, h5⟩)
  · rcases hr.2 hj with h1 | h7
    · exact Or.inl h1
    · rcases hc.1 hi with h1 | h5 <;> omega
  · rcases hr.1 hj with h1 | h5
    · exact Or.inl h1
    · rcases hc.2 hi with h1 | h7 <;> omega
  · exact (hr.2 hj).imp_right (fun h7 => Or.inr ⟨hi, hj, h7⟩)

/-- The same restriction using the physical coordinates of the original
magic square. In those coordinates class 7 can occur at a side midpoint. -/
theorem board_core_prime_positions_physical {g : Fin 3 → Fin 3 → ℤ} {s : ℤ}
    (lines : Lines g s) (prim : Primitive g)
    (sq : ∀ i j, PositiveSquare (g i j)) (i j : Fin 3) {p : ℕ}
    (hp : p.Prime) (hd : p ∣ residual (root g) i j) :
    let (r, t) := position i j
    p % 8 = 1 ∨ (r = 1 ∧ t = 1 ∧ p % 8 = 5) ∨
      (((r = 1 ∧ t ≠ 1) ∨ (r ≠ 1 ∧ t = 1)) ∧ p % 8 = 7) := by
  have center : ∀ x y, x = 1 → y = 1 →
      (position x y).1 = 1 ∧ (position x y).2 = 1 := by decide
  have corners : ∀ x y, x ≠ 1 → y ≠ 1 →
      ((position x y).1 = 1 ∧ (position x y).2 ≠ 1) ∨
      ((position x y).1 ≠ 1 ∧ (position x y).2 = 1) := by decide
  change p % 8 = 1 ∨ ((position i j).1 = 1 ∧ (position i j).2 = 1 ∧ p % 8 = 5) ∨ _
  rcases board_core_prime_positions lines prim sq i j hp hd with h1 | ⟨hi, hj, h5⟩ | ⟨hi, hj, h7⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨(center i j hi hj).1, (center i j hi hj).2, h5⟩)
  · exact Or.inr (Or.inr ⟨corners i j hi hj, h7⟩)

#print axioms board_core_prime_positions
#print axioms board_core_prime_positions_physical

end MagicSquareCenter.CubeCore
