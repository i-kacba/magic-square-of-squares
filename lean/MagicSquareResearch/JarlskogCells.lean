import MagicSquareResearch.Center
import Mathlib.Data.Int.ModEq

/-! The negative Jarlskog invariant is a square modulo each magic cell. -/

namespace MagicSquareCenter.JarlskogCells

def J (m a b : ℤ) : ℤ :=
  3*m^4 - 6*(a^2+b^2)*m^2 - (a^2-b^2)^2

def F (m a b : ℤ) : ℤ := -J m a b

theorem center_dvd (m a b : ℤ) :
    m^2 ∣ F m a b - (a^2-b^2)^2 := by
  refine ⟨-3*m^2 + 6*(a^2+b^2), ?_⟩
  unfold F J
  ring

theorem edge_dvd (m a b : ℤ) :
    m-a ∣ F m a b - (2*a^2+b^2)^2 := by
  refine ⟨-3*(m+a)*(m^2-a^2-2*b^2), ?_⟩
  unfold F J
  ring

theorem corner_dvd (m a b : ℤ) :
    m-a-b ∣ F m a b - (2*(a+b)*(a-b))^2 := by
  refine ⟨-3*(m+a+b)*(m^2-(a-b)^2), ?_⟩
  unfold F J
  ring

theorem cell_sq_mod (m a b : ℤ) {i j : ℤ}
    (hi : -1 ≤ i ∧ i ≤ 1) (hj : -1 ≤ j ∧ j ≤ 1) :
    ∃ r : ℤ, r^2 ≡ F m a b [ZMOD m+i*a+j*b] := by
  suffices ∃ r : ℤ, m+i*a+j*b ∣ F m a b - r^2 by
    obtain ⟨r, hr⟩ := this
    exact ⟨r, Int.modEq_iff_dvd.mpr hr⟩
  have hi' : i = -1 ∨ i = 0 ∨ i = 1 := by omega
  have hj' : j = -1 ∨ j = 0 ∨ j = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl
  · refine ⟨2*(a+b)*(a-b), ?_⟩
    convert corner_dvd m a b using 1
    ring
  · refine ⟨2*a^2+b^2, ?_⟩
    convert edge_dvd m a b using 1
    ring
  · refine ⟨2*(a+b)*(a-b), ?_⟩
    convert corner_dvd m a (-b) using 1 <;> (try unfold F J) <;> ring
  · refine ⟨2*b^2+a^2, ?_⟩
    convert edge_dvd m b a using 1 <;> (try unfold F J) <;> ring
  · have hm : m ∣ m^2 := ⟨m, by ring⟩
    exact ⟨a^2-b^2, by simpa using hm.trans (center_dvd m a b)⟩
  · refine ⟨2*b^2+a^2, ?_⟩
    convert edge_dvd m (-b) a using 1 <;> (try unfold F J) <;> ring
  · refine ⟨2*(a+b)*(a-b), ?_⟩
    convert corner_dvd m (-a) b using 1 <;> (try unfold F J) <;> ring
  · refine ⟨2*a^2+b^2, ?_⟩
    convert edge_dvd m (-a) b using 1 <;> (try unfold F J) <;> ring
  · refine ⟨2*(a+b)*(a-b), ?_⟩
    convert corner_dvd m (-a) (-b) using 1 <;> (try unfold F J) <;> ring

/-- All nine physical cells admit a square root of `-J` modulo the cell. -/
theorem grid_sq_mod (m a b : ℤ) (i j : Fin 3) :
    ∃ r : ℤ, r^2 ≡ F m a b [ZMOD grid m a b i j] := by
  have form :
      let x := grid 0 1 0 i j
      let y := grid 0 0 1 i j
      (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) ∧
        grid m a b i j = m+x*a+y*b := by
    fin_cases i <;> fin_cases j <;> norm_num [grid] <;> ring
  obtain ⟨hx, hy, h⟩ := form
  rw [h]
  exact cell_sq_mod m a b hx hy

/-- Any divisor of a cell that does not divide `J` sees a nonzero square. -/
theorem grid_nonzero_sq_mod {m a b p : ℤ} {i j : Fin 3}
    (hp : p ∣ grid m a b i j) (hJ : ¬ p ∣ J m a b) :
    ∃ r : ℤ, r^2 ≡ F m a b [ZMOD p] ∧ ¬ p ∣ r^2 := by
  obtain ⟨r, hr⟩ := grid_sq_mod m a b i j
  have hd := hp.trans (Int.modEq_iff_dvd.mp hr)
  refine ⟨r, Int.modEq_iff_dvd.mpr hd, ?_⟩
  intro hs
  have hF : p ∣ F m a b := by simpa only [sub_add_cancel] using dvd_add hd hs
  exact hJ (by simpa [F] using hF)

theorem J_mod_144 {m a b : ℤ} (hm : m ≡ 1 [ZMOD 24])
    (ha : (24 : ℤ) ∣ a) (hb : (24 : ℤ) ∣ b) :
    J m a b ≡ 3 [ZMOD 144] := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hm.symm
  have hm' : m = 1+24*k := by omega
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-k*(1+12*k)*(m^2+1) + 24*(u^2+v^2)*m^2 + 2304*(u^2-v^2)^2, ?_⟩
  rw [hm']
  unfold J
  ring

#print axioms center_dvd
#print axioms edge_dvd
#print axioms corner_dvd
#print axioms cell_sq_mod
#print axioms grid_sq_mod
#print axioms grid_nonzero_sq_mod
#print axioms J_mod_144

end MagicSquareCenter.JarlskogCells
