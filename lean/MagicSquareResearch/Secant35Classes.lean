import MagicSquareResearch.WitnessOneDescent
import MagicSquareResearch.Descent195Classes

/-! The two Kummer class lists for the plus curve at slope -3/5. -/

namespace MagicSquareSecant35

open MagicSquareDescent195
open MagicSquares.Witness.OneDescent

private theorem original_class {d : ℤ} (pos : 0 < d) (hs : Squarefree d) (hd : d ∣ 20736)
    (hq : Quartic d (-337) (20736 / d)) : d = 1 := by
  have hd6 : d ∣ 6 := (hs.dvd_pow_iff_dvd (by decide : (8 : ℕ) ≠ 0)).mp
    (hd.trans (by decide : (20736 : ℤ) ∣ 6 ^ 8))
  have bound := Int.le_of_dvd (by decide : (0 : ℤ) < 6) hd6
  obtain ⟨r, s, n, cp, eq⟩ := hq
  have cop := Int.isCoprime_iff_nat_coprime.mp cp
  have obs := descent_obstructions (m := r) (n := s) (y := n) cop
  unfold descentForm at obs
  interval_cases d
  · rfl
  · exact (obs.1 (by simpa using eq)).elim
  · exact (obs.2.1 (by simpa using eq)).elim
  · norm_num at hd6
  · norm_num at hd6
  · exact (obs.2.2.1 (by simpa using eq)).elim

theorem original_square {x y : ℚ} (hx : x ≠ 0) (hy : eplus x y) : IsSquare x := by
  unfold eplus at hy
  have xpos : 0 < x := by
    by_contra! h
    have neg : x < 0 := lt_of_le_of_ne h hx
    have prodneg : x * (x - 81) * (x - 256) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg neg (by linarith)) (by linarith)
    nlinarith only [prodneg, hy, sq_nonneg y]
  obtain ⟨d, hsf, hd, hc, q, eq⟩ :=
    quartic_of_point (a := -337) (b := 20736) (x := x) (y := y) hx (by norm_num; linear_combination hy)
  have dp : 0 < d := by
    have hpos : 0 < (d : ℚ) := by
      by_contra! hn
      rw [eq] at xpos
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg q))) xpos
    exact_mod_cast hpos
  have done := original_class dp hsf hd hc
  exact (isSquare_iff_exists_sq x).mpr ⟨q, by simpa [done] using eq⟩

private theorem dual_no_charts :
    NoChart 64 674 (-875) (-35) ∧ NoChart 64 674 (-6125) (-5) ∧
      NoChart 64 674 6125 5 ∧ NoChart 64 674 875 35 := by
  unfold NoChart
  decide +kernel

private theorem dual_obstruction {d e : ℤ} (h : NoChart 64 674 e d) : ¬Quartic d 674 e := by
  rintro ⟨r, s, n, cp, eq⟩
  let R := ZMod 64
  have hr : (n : R) ^ 2 = descentForm (674 : R) e d (r : R) s := by
    have hc := congrArg (fun z : ℤ => (z : ZMod 64)) eq
    change ((n ^ 2 : ℤ) : ZMod 64) =
      ((d * r ^ 4 + 674 * r ^ 2 * s ^ 2 + e * s ^ 4 : ℤ) : ZMod 64) at hc
    push_cast at hc
    simpa [R, descentForm] using hc
  have unit_of (z : ℤ) (hz : ¬2 ∣ z.natAbs) : IsUnit (z : R) := by
    have h₀ : IsUnit (z.natAbs : ZMod (2 ^ 6)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two (by decide)).mpr hz
    have h₁ : IsUnit ((|z| : ℤ) : R) := by rwa [← Int.natCast_natAbs, Int.cast_natCast]
    by_cases hz' : 0 ≤ z
    · rwa [abs_of_nonneg hz'] at h₁
    · rw [abs_of_neg (lt_of_not_ge hz'), Int.cast_neg] at h₁
      simpa using h₁.neg
  have chart (t : R) : (↑n * t ^ 2) ^ 2 = descentForm (674 : R) e d ((r : R) * t) ((s : R) * t) := by
    unfold descentForm at hr ⊢
    linear_combination t ^ 4 * hr
  have inv (z : R) (hz : IsUnit z) : ∃ t : R, z * t = 1 := by
    refine ⟨↑hz.unit⁻¹, ?_⟩
    calc
      _ = (↑hz.unit : R) * ↑hz.unit⁻¹ := congrArg (fun w : R => w * ↑hz.unit⁻¹) hz.unit_spec.symm
      _ = 1 := by simp
  by_cases hs : 2 ∣ s.natAbs
  · have hnot : ¬2 ∣ r.natAbs := by
      intro hd
      exact Nat.prime_two.not_dvd_one ((Int.isCoprime_iff_nat_coprime.mp cp).gcd_eq_one ▸ Nat.dvd_gcd hd hs)
    obtain ⟨t, ht⟩ := inv _ (unit_of r hnot)
    have z := chart t
    rw [ht] at z
    exact h.2 _ _ z
  · obtain ⟨t, ht⟩ := inv _ (unit_of s hs)
    have z := chart t
    rw [ht] at z
    exact h.1 _ _ z

private theorem dual_entries :
    ∀ i : Fin 71, let d : ℤ := (i.val : ℤ) - 35
      d ∣ 35 → d = 1 ∨ d = -1 ∨ d = 7 ∨ d = -7 ∨ d = -35 ∨ d = -5 ∨ d = 5 ∨ d = 35 := by
  decide +kernel

theorem dual_classes {d : ℤ} (hs : Squarefree d) (hd : d ∣ 30625)
    (hq : Quartic d 674 (30625 / d)) : d = 1 ∨ d = -1 ∨ d = 7 ∨ d = -7 := by
  have hd35 : d ∣ 35 := (hs.dvd_pow_iff_dvd (by decide : (4 : ℕ) ≠ 0)).mp
    (hd.trans (by decide : (30625 : ℤ) ∣ 35 ^ 4))
  have hnat : d.natAbs ∣ 35 := by simpa using Int.natAbs_dvd_natAbs.mpr hd35
  have habs : d.natAbs ≤ 35 := Nat.le_of_dvd (by decide) hnat
  let i : Fin 71 := ⟨(d + 35).toNat, by omega⟩
  have hi : (i.val : ℤ) - 35 = d := by dsimp [i]; omega
  have entries := dual_entries i
  dsimp only at entries
  rw [hi] at entries
  rcases entries hd35 with h | h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact (dual_obstruction dual_no_charts.1 (by norm_num [h] at hq; exact hq)).elim
  · exact (dual_obstruction dual_no_charts.2.1 (by norm_num [h] at hq; exact hq)).elim
  · exact (dual_obstruction dual_no_charts.2.2.1 (by norm_num [h] at hq; exact hq)).elim
  · exact (dual_obstruction dual_no_charts.2.2.2 (by norm_num [h] at hq; exact hq)).elim

#print axioms original_square
#print axioms dual_classes

end MagicSquareSecant35
