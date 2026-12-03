import MagicSquareResearch.Archimedean
import MagicSquareResearch.Offsets

/-! A center-only lower bound for the product of the two grid steps. -/

namespace MagicSquareCenter

/-- Two distinct opposite squares force a gap of order `e^(3/2)`. -/
theorem Offset.step_sq_gt {e : ℕ} {d : ℤ} (he : 0 < e) (h : Offset e d) :
    2*(e : ℤ)^3 < d^2 := by
  obtain ⟨hd, ⟨hlo, u, hu⟩, ⟨_, v, hv⟩⟩ := h
  have hu0 : 0 < (u : ℤ) := by
    by_contra! h
    have hz : (u : ℤ) = 0 := le_antisymm h (by positivity)
    rw [hu, hz] at hlo
    norm_num at hlo
  have huv : (u : ℤ) < v := by
    by_contra! h
    have hs := pow_le_pow_left₀ (show 0 ≤ (v : ℤ) by positivity) h 2
    linarith only [hu, hv, hd, hs]
  have hsum : (u : ℤ)^2 + (v : ℤ)^2 = 2*(e : ℤ)^2 := by
    linarith only [hu, hv]
  have sqModTwo (z : ℤ) : z^2 % 2 = z % 2 := by
    rw [pow_two, Int.mul_emod]
    have hz : z % 2 = 0 ∨ z % 2 = 1 := by omega
    rcases hz with h | h <;> rw [h] <;> decide
  have hparity : (v : ℤ) % 2 = (u : ℤ) % 2 := by
    have hs := congrArg (fun z : ℤ => z % 2) hsum
    change ((u : ℤ)^2 + (v : ℤ)^2) % 2 = (2*(e : ℤ)^2) % 2 at hs
    rw [Int.add_emod, sqModTwo, sqModTwo] at hs
    omega
  obtain ⟨x, hx⟩ : ∃ x : ℤ, (v : ℤ)+u = 2*x :=
    ⟨((v : ℤ)+u)/2, by omega⟩
  let y := x - (u : ℤ)
  have hy : 0 < y := by dsimp [y]; omega
  have hxy : y < x := by dsimp [y]; omega
  have hv' : (v : ℤ) = 2*x-u := by omega
  rw [hv'] at hv
  have hcircle : x^2+y^2 = (e : ℤ)^2 := by
    dsimp [y]
    nlinarith only [hu, hv]
  have harea : d = 2*x*y := by
    dsimp [y]
    nlinarith only [hu, hv]
  have hxlt : x < (e : ℤ) := by
    by_contra! h
    have hs := pow_le_pow_left₀ (show 0 ≤ (e : ℤ) by positivity) h 2
    nlinarith only [hcircle, hs, sq_pos_of_pos hy]
  have hxsmall :=
    pow_le_pow_left₀ (show 0 ≤ x by omega) (show x ≤ (e : ℤ)-1 by omega) 2
  have hyle : (e : ℤ) ≤ y^2 := by
    have he' : 1 ≤ (e : ℤ) := by omega
    nlinarith only [hcircle, hxsmall, he']
  have hxlarge : (e : ℤ)^2 < 2*x^2 := by
    have hs := pow_lt_pow_left₀ hxy hy.le (by decide : (2 : ℕ) ≠ 0)
    linarith only [hcircle, hs]
  have hs := mul_lt_mul_of_pos_right hxlarge (sq_pos_of_pos hy)
  have ht := mul_le_mul_of_nonneg_left hyle (sq_nonneg (e : ℤ))
  rw [harea]
  nlinarith only [hs, ht]

private theorem offset_abs {e : ℕ} {d : ℤ} (hd : d ≠ 0)
    (lo : PositiveSquare ((e : ℤ)^2-d)) (hi : PositiveSquare ((e : ℤ)^2+d)) :
    Offset e |d| := by
  refine ⟨abs_pos.mpr hd, ?_⟩
  rcases le_total 0 d with h | h
  · simpa only [abs_of_nonneg h] using And.intro lo hi
  · simpa [abs_of_nonpos h, sub_eq_add_neg] using And.intro hi lo

/-- A positive square grid with two nonzero steps forces a large step product. -/
theorem grid_step_product_strong {e : ℕ} {a b : ℤ} (he : 0 < e)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    (e : ℤ)^7 < 11*(a*b)^2 := by
  let n := (e : ℤ)^2 - |a| - |b|
  by_cases h : 2*(|a|+|b|) ≤ (e : ℤ)^2
  · have hn : (e : ℤ)^2 ≤ 2*n := by dsimp [n]; omega
    have hpow := pow_le_pow_left₀ (sq_nonneg (e : ℤ)) hn 7
    rw [mul_pow] at hpow
    have hgap : 256*n^7 < 225*(a*b)^4 := Archimedean.grid_fourth_gap ha hb sq
    have hs : ((e : ℤ)^7)^2 < (11*(a*b)^2)^2 := by
      nlinarith only [hpow, hgap, show 0 ≤ (a*b)^4 by positivity]
    by_contra! hle
    exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) hle 2)) hs
  · have agap : 2*(e : ℤ)^3 < a^2 := by
      have off := offset_abs ha (by simpa [grid] using sq 2 2) (by simpa [grid] using sq 0 0)
      simpa only [Even.pow_abs (by decide : Even 2)] using off.step_sq_gt he
    have bgap : 2*(e : ℤ)^3 < b^2 := by
      have off := offset_abs hb (by simpa [grid] using sq 2 0) (by simpa [grid] using sq 0 2)
      simpa only [Even.pow_abs (by decide : Even 2)] using off.step_sq_gt he
    have large {u v : ℤ} (hu : (e : ℤ)^2 < 4*|u|) (hv : 2*(e : ℤ)^3 < v^2) :
        (e : ℤ)^7 < 8*(u*v)^2 := by
      have hu2 := pow_lt_pow_left₀ hu (sq_nonneg _) (by decide : (2 : ℕ) ≠ 0)
      rw [mul_pow, Even.pow_abs (by decide : Even 2)] at hu2
      have hs := mul_lt_mul_of_pos_right hu2 (show 0 < 2*(e : ℤ)^3 by positivity)
      have ht := mul_le_mul_of_nonneg_left hv.le (show 0 ≤ (4 : ℤ)^2*u^2 by positivity)
      nlinarith only [hs, ht]
    have hlarge : (e : ℤ)^2 < 4*|a| ∨ (e : ℤ)^2 < 4*|b| := by omega
    have bound : (e : ℤ)^7 < 8*(a*b)^2 := by
      rcases hlarge with h | h
      · exact large h bgap
      · simpa only [mul_comm b a] using large h agap
    linarith only [bound, sq_nonneg (a*b)]

theorem grid_step_product {e : ℕ} {a b : ℤ} (he : 0 < e) (ha : a ≠ 0) (hb : b ≠ 0)
    (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    (e : ℤ)^7 < 16*(a*b)^2 := by
  linarith only [grid_step_product_strong he ha hb sq, sq_nonneg (a*b)]

#print axioms Offset.step_sq_gt
#print axioms grid_step_product_strong
#print axioms grid_step_product

end MagicSquareCenter
