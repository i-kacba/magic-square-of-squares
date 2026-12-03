import Mathlib
import MagicSquareResearch.Corner195

/-! Local certificates for the two curves in the 2-isogeny descent of 195a5. -/

namespace MagicSquareDescent195

theorem to_split_model {X Y : ℚ}
    (h : Y ^ 2 + X * Y = X ^ 3 - 8125 * X - 282568) :
    (8 * Y + 4 * X) ^ 2 = (4 * X + 209) * (4 * X + 209 - 1) * (4 * X + 209 - 625) := by
  linear_combination 64 * h

theorem cremona_of_split_model
    (h : ∀ x y : ℚ, y ^ 2 = x * (x - 1) * (x - 625) → y = 0) :
    MagicSquareCorner.Cremona195 := by
  intro X Y eq
  have zero := h _ _ (to_split_model eq)
  linarith only [zero]

/-- Integral quartic for a squareclass on a model with a rational point of order two. -/
def Quartic (d a e : ℤ) : Prop :=
  ∃ r s n : ℤ, IsCoprime r s ∧ n ^ 2 = d * r ^ 4 + a * r ^ 2 * s ^ 2 + e * s ^ 4

private theorem not_coprime_of_dvd {p r s : ℤ} (hp : 1 < p)
    (hr : p ∣ r) (hs : p ∣ s) (h : IsCoprime r s) : False := by
  obtain ⟨a, b, hab⟩ := h
  have hone : p ∣ 1 := hab ▸ dvd_add (dvd_mul_of_dvd_right hr a) (dvd_mul_of_dvd_right hs b)
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hone
  omega

private theorem local3 :
    ∀ r s n : ZMod 3, n ^ 2 = 2 * r ^ 4 + r ^ 2 * s ^ 2 + 2 * s ^ 4 →
      r = 0 ∧ s = 0 := by decide +kernel

theorem no_class5 : ¬Quartic 5 (-626) 125 := by
  rintro ⟨r, s, n, h, eq⟩
  have hcast := congrArg (fun t : ℤ => (t : ZMod 3)) eq
  change ((n ^ 2 : ℤ) : ZMod 3) = ((5 * r ^ 4 + (-626) * r ^ 2 * s ^ 2 + 125 * s ^ 4 : ℤ) : ZMod 3) at hcast
  push_cast at hcast
  have h5 : (5 : ZMod 3) = 2 := by decide +kernel
  have ha : (-626 : ZMod 3) = 1 := by decide +kernel
  have he : (125 : ZMod 3) = 2 := by decide +kernel
  rw [h5, ha, he, one_mul] at hcast
  have hzero := local3 r s n hcast
  exact not_coprime_of_dvd (by decide : (1 : ℤ) < 3)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp hzero.1)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd s 3).mp hzero.2) h

private theorem local5 :
    ∀ d e r s n : ZMod 5, (d = 2 ∧ e = 3) ∨ (d = 3 ∧ e = 2) →
      n ^ 2 = d * r ^ 4 + 3 * r ^ 2 * s ^ 2 + e * s ^ 4 →
      r = 0 ∧ s = 0 := by decide +kernel

theorem no_dual_class_mod5 {d e : ℤ}
    (hc : ((d : ZMod 5) = 2 ∧ (e : ZMod 5) = 3) ∨ ((d : ZMod 5) = 3 ∧ (e : ZMod 5) = 2)) :
    ¬Quartic d 313 e := by
  rintro ⟨r, s, n, h, eq⟩
  have hcast := congrArg (fun t : ℤ => (t : ZMod 5)) eq
  change ((n ^ 2 : ℤ) : ZMod 5) = ((d * r ^ 4 + 313 * r ^ 2 * s ^ 2 + e * s ^ 4 : ℤ) : ZMod 5) at hcast
  push_cast at hcast
  have ha : (313 : ZMod 5) = 3 := by decide +kernel
  rw [ha] at hcast
  have hzero := local5 d e r s n hc hcast
  exact not_coprime_of_dvd (by decide : (1 : ℤ) < 5)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd r 5).mp hzero.1)
    ((ZMod.intCast_zmod_eq_zero_iff_dvd s 5).mp hzero.2) h

private theorem local16 :
    ∀ d r s n : ZMod 16, d.val % 4 = 2 →
      n ^ 2 = d * r ^ 4 + 9 * r ^ 2 * s ^ 2 + 8 * s ^ 4 →
      r.val % 2 = 0 ∧ s.val % 2 = 0 := by
  decide +kernel

theorem no_dual_class_mod16 {d e : ℤ} (hd : (d : ZMod 16).val % 4 = 2)
    (he : (e : ZMod 16) = 8) : ¬Quartic d 313 e := by
  rintro ⟨r, s, n, h, eq⟩
  have hcast := congrArg (fun t : ℤ => (t : ZMod 16)) eq
  change ((n ^ 2 : ℤ) : ZMod 16) = ((d * r ^ 4 + 313 * r ^ 2 * s ^ 2 + e * s ^ 4 : ℤ) : ZMod 16) at hcast
  push_cast at hcast
  have h313 : (313 : ZMod 16) = 9 := by decide +kernel
  rw [h313, he] at hcast
  obtain ⟨hr, hs⟩ := local16 d r s n hd hcast
  have hr' := ZMod.val_intCast (n := 16) r
  have hs' := ZMod.val_intCast (n := 16) s
  exact not_coprime_of_dvd (by decide : (1 : ℤ) < 2) (by omega) (by omega) h

private theorem dual_entries :
    ∀ i : Fin 157, let d : ℤ := (i.val : ℤ) - 78
      d ∣ 78 →
      d = 1 ∨ d = -1 ∨ d = 39 ∨ d = -39 ∨
      (((d : ZMod 5) = 2 ∧ ((24336 / d : ℤ) : ZMod 5) = 3) ∨
        ((d : ZMod 5) = 3 ∧ ((24336 / d : ℤ) : ZMod 5) = 2)) ∨
      ((d : ZMod 16).val % 4 = 2 ∧ ((24336 / d : ℤ) : ZMod 16) = 8) := by
  decide +kernel

theorem dual_classes {d : ℤ} (hs : Squarefree d) (hd : d ∣ 24336)
    (hq : Quartic d 313 (24336 / d)) : d = 1 ∨ d = -1 ∨ d = 39 ∨ d = -39 := by
  have hd78 : d ∣ 78 := (hs.dvd_pow_iff_dvd (by decide : (4 : ℕ) ≠ 0)).mp
    (hd.trans (by decide : (24336 : ℤ) ∣ 78 ^ 4))
  have hnat : d.natAbs ∣ 78 := by simpa using Int.natAbs_dvd_natAbs.mpr hd78
  have habs : d.natAbs ≤ 78 := Nat.le_of_dvd (by decide) hnat
  let i : Fin 157 := ⟨(d + 78).toNat, by omega⟩
  have hi : (i.val : ℤ) - 78 = d := by dsimp [i]; omega
  have entries := dual_entries i
  dsimp only at entries
  rw [hi] at entries
  rcases entries hd78 with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact (no_dual_class_mod5 h hq).elim
  · exact (no_dual_class_mod16 h.1 h.2 hq).elim

theorem original_class {d : ℤ} (pos : 0 < d) (hs : Squarefree d) (hd : d ∣ 625)
    (hq : Quartic d (-626) (625 / d)) : d = 1 := by
  have hd5 : d ∣ 5 := (hs.dvd_pow_iff_dvd (by decide : (4 : ℕ) ≠ 0)).mp
    (hd.trans (by decide : (625 : ℤ) ∣ 5 ^ 4))
  have bound := Int.le_of_dvd (by decide : (0 : ℤ) < 5) hd5
  interval_cases d <;> first | rfl | exact (no_class5 hq).elim | norm_num at hd5

theorem dual_examples :
    ((0 : ℚ) ^ 2 = (-144) * (-144 + 144) * (-144 + 169)) ∧
    ((3900 : ℚ) ^ 2 = 156 * (156 + 144) * (156 + 169)) ∧
    ((156 : ℚ) ^ 2 = (-156) * (-156 + 144) * (-156 + 169)) := by
  norm_num

#print axioms dual_classes
#print axioms original_class
#print axioms dual_examples
#print axioms cremona_of_split_model
#print axioms no_class5
#print axioms no_dual_class_mod5
#print axioms no_dual_class_mod16

end MagicSquareDescent195
