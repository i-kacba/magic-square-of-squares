import MagicSquareResearch.WitnessAdmissible
import Mathlib.Data.Nat.GCD.Basic

/-! Independent reduction of opposite pairs, and the common center that
must be recovered when two such pairs are put back together. -/

namespace MagicSquares.Witness

open MagicSquareCenter

/-- This factor can be divided out of the three roots of an opposite pair. -/
def pairScale (e u v : ℕ) : ℕ := e.gcd (u.gcd v)

private theorem prime_dvd_offset_of_scale {p e u v : ℕ} {d : ℤ}
    (h : p ∣ pairScale e u v) (hu : (u : ℤ)^2 = (e : ℤ)^2 + d) : (p : ℤ) ∣ d := by
  have hpe : p ∣ e := h.trans (Nat.gcd_dvd_left e _)
  have hpu : p ∣ u := h.trans ((Nat.gcd_dvd_right e _).trans (Nat.gcd_dvd_left u v))
  rw [show d = (u : ℤ)^2 - (e : ℤ)^2 by omega, pow_two, pow_two]
  exact dvd_sub (dvd_mul_of_dvd_left (by exact_mod_cast hpu) _)
    (dvd_mul_of_dvd_left (by exact_mod_cast hpe) _)

theorem no_two_directions {p : ℕ} {a b : ℤ} {i j : Fin 4}
    (hp : p.Prime) (hp₂ : p ≠ 2) (hij : i ≠ j)
    (hab : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    ¬ ((p : ℤ) ∣ directions a b i ∧ (p : ℤ) ∣ directions a b j) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact hp₂ ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp.ne_one)
  have hnot : ¬ ((a : ZMod p) = 0 ∧ (b : ZMod p) = 0) := fun ⟨ha, hb⟩ =>
    hab ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha,
      (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hb⟩
  rintro ⟨hI, hJ⟩
  have hi := (ZMod.intCast_zmod_eq_zero_iff_dvd (directions a b i) p).mpr hI
  have hj := (ZMod.intCast_zmod_eq_zero_iff_dvd (directions a b j) p).mpr hJ
  apply hnot
  clear hab hnot hI hJ
  fin_cases i <;> fin_cases j <;>
    simp [directions, Int.cast_add, Int.cast_sub] at hij hi hj
  all_goals constructor
  all_goals first
    | assumption
    | linear_combination hi + hj
    | linear_combination hi - hj
    | linear_combination hj - hi
    | exact (mul_eq_zero.mp (show (2 : ZMod p) * (a : ZMod p) = 0 by
        linear_combination hi + hj)).resolve_left htwo
    | exact (mul_eq_zero.mp (show (2 : ZMod p) * (b : ZMod p) = 0 by
        first | linear_combination hi - hj | linear_combination hj - hi)).resolve_left htwo

/-- In a primitive candidate, the least common multiple of the
independently reduced centers of any two different opposite pairs is
the original center root. -/
theorem primitive_reduced_pair_centers_lcm {e u v x y : ℕ} {a b : ℤ} {i j : Fin 4}
    (hij : i ≠ j)
    (hsq : ∀ r s, PositiveSquare (grid ((e : ℤ)^2) a b r s))
    (prim : Primitive (grid ((e : ℤ)^2) a b))
    (hI : (u : ℤ)^2 = (e : ℤ)^2 + directions a b i ∧
      (v : ℤ)^2 = (e : ℤ)^2 - directions a b i)
    (hJ : (x : ℤ)^2 = (e : ℤ)^2 + directions a b j ∧
      (y : ℤ)^2 = (e : ℤ)^2 - directions a b j) :
    (e / pairScale e u v).lcm (e / pairScale e x y) = e := by
  have hc : Nat.Coprime (pairScale e u v) (pairScale e x y) := by
    apply Nat.coprime_of_dvd'
    intro p hp hpI hpJ
    have he : p ∣ e := hpI.trans (Nat.gcd_dvd_left e _)
    have hp₂ : p ≠ 2 := by
      rintro rfl
      have ho := Nat.odd_iff.mp (primitive_center_odd prim hsq)
      omega
    exact (no_two_directions hp hp₂ hij
      (primitive_center_prime_not_dvd_both_offsets prim hp he)
      ⟨prime_dvd_offset_of_scale hpI hI.1, prime_dvd_offset_of_scale hpJ hJ.1⟩).elim
  have hgI : pairScale e u v ∣ e := Nat.gcd_dvd_left e _
  have hgJ : pairScale e x y ∣ e := Nat.gcd_dvd_left e _
  rw [Nat.div_lcm_eq_div_gcd hgI hgJ, hc.gcd_eq_one, Nat.div_one]

/-- Two opposite square pairs disprove descent by dividing the common
center by the scale of either pair and keeping the other pair's roots at
the same scale. The positive offsets also fit below the center entry. -/
theorem pairwise_rescaling_obstruction :
    let e : ℕ := 19897
    let a : ℕ := 111394920
    let b : ℕ := 153683640
    0 < a ∧ a < b ∧ a + b < e^2 ∧
    (22523 : ℤ)^2 = (e : ℤ)^2 + a ∧
    (16867 : ℤ)^2 = (e : ℤ)^2 - a ∧
    (23443 : ℤ)^2 = (e : ℤ)^2 + b ∧
    (15563 : ℤ)^2 = (e : ℤ)^2 - b ∧
    pairScale e 22523 16867 = 101 ∧ pairScale e 23443 15563 = 197 ∧
    ¬ (101 : ℕ) ∣ 23443 ∧ ¬ (197 : ℕ) ∣ 22523 ∧
    (e / 101).lcm (e / 197) = e := by
  decide

private def reverseIndex : Fin 3 → Fin 3 := ![2, 1, 0]

private theorem reverse_index_eq_sub : ∀ i : Fin 3, 2 - i = reverseIndex i := by decide

/-- A quarter-turn acts on the corner parameters by `(a,b) ↦ (b,-a)`. -/
theorem grid_quarter_turn (m a b : ℤ) (i j : Fin 3) :
    grid m a b j (2 - i) = grid m b (-a) i j := by
  rw [reverse_index_eq_sub]
  fin_cases i <;> fin_cases j <;> simp [grid, reverseIndex] <;> ring

/-- A left-to-right reflection exchanges the two corner parameters. -/
theorem grid_reflect_left_right (m a b : ℤ) (i j : Fin 3) :
    grid m a b i (2 - j) = grid m b a i j := by
  rw [reverse_index_eq_sub]
  fin_cases i <;> fin_cases j <;> simp [grid, reverseIndex] <;> ring

/-- Both generators of the dihedral symmetries preserve corner positions. -/
theorem grid_symmetry_preserves_corners :
    ∀ i j : Fin 3, ((i ≠ 1 ∧ j ≠ 1) ↔ (j ≠ 1 ∧ 2 - i ≠ 1)) ∧
      ((i ≠ 1 ∧ j ≠ 1) ↔ (i ≠ 1 ∧ 2 - j ≠ 1)) := by decide

#print axioms primitive_reduced_pair_centers_lcm
#print axioms pairwise_rescaling_obstruction
#print axioms grid_quarter_turn
#print axioms grid_reflect_left_right
#print axioms grid_symmetry_preserves_corners

end MagicSquares.Witness
