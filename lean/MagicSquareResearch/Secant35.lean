import MagicSquareResearch.Secant35Classes
import MagicSquareResearch.Secant35Dyadic

/-! Explicit halving and infinite descent on the plus curve at slope -3/5. -/

namespace MagicSquareSecant35

open MagicSquareDescent195
open MagicSquares.Witness.OneDescent

private theorem to_dual {x y s : ℚ} (hs : x = s ^ 2) (hs0 : s ≠ 0) (hy : eplus x y) :
    ∃ z w : ℚ, z ≠ 0 ∧ w ^ 2 = z * (z + 49) * (z + 625) ∧
      x = (z + 674 + 30625 / z) / 4 ∧ x - 81 = (z + 175) ^ 2 / (4 * z) := by
  unfold eplus at hy
  let z := (4 * x - 674 + 4 * y / s) / 2
  have hv : (4 * y / s) ^ 2 = (4 * x - 674) ^ 2 - 122500 := by
    rw [div_pow, mul_pow, hy, ← hs]
    have hx : x ≠ 0 := hs ▸ pow_ne_zero _ hs0
    field_simp
    ring
  have hquad : z ^ 2 - (4 * x - 674) * z + 30625 = 0 := by
    dsimp [z]
    linear_combination hv / 4
  have hz : z ≠ 0 := by intro eq; norm_num [eq] at hquad
  have hxz : x = (z + 674 + 30625 / z) / 4 := by
    field_simp
    linear_combination -hquad
  refine ⟨z, 2 * s * z, hz, ?_, hxz, ?_⟩
  · rw [mul_pow, mul_pow, ← hs]
    linear_combination -z * hquad
  · field_simp
    linear_combination -hquad

private theorem split_of_roots {x p q r : ℚ} (hp : x = p ^ 2)
    (hq : x - 81 = q ^ 2) (hr : x - 256 = r ^ 2) (hr0 : r ≠ 0) : Split x := by
  refine ⟨?_, (isSquare_iff_exists_sq _).mpr ⟨p, hp⟩,
    (isSquare_iff_exists_sq _).mpr ⟨q, hq⟩, (isSquare_iff_exists_sq _).mpr ⟨r, hr⟩⟩
  nlinarith only [hr, sq_pos_of_ne_zero hr0]

private theorem dup_congr {u x : ℚ} (hu : Split u)
    (hx : x * (x - 81) * (x - 256) ≠ 0)
    (h : (u ^ 2 - 20736) ^ 2 * (4 * x * (x - 81) * (x - 256)) =
      (x ^ 2 - 20736) ^ 2 * (4 * u * (u - 81) * (u - 256))) : Dup u = Dup x := by
  have up := hu.1
  have dx : (4 : ℚ) * x * (x - 81) * (x - 256) ≠ 0 := by
    rw [show (4 : ℚ) * x * (x - 81) * (x - 256) = 4 * (x * (x - 81) * (x - 256)) by ring]
    exact mul_ne_zero (by norm_num) hx
  have du : (4 : ℚ) * u * (u - 81) * (u - 256) ≠ 0 := by
    have hu0 : 0 < u := by linarith
    have hu81 : 0 < u - 81 := by linarith
    have hu256 : 0 < u - 256 := by linarith
    positivity
  exact (div_eq_div_iff du dx).mpr h

theorem split_representative {x y : ℚ} (hy0 : y ≠ 0) (hy : eplus x y) :
    ∃ u : ℚ, Split u ∧ Dup u = Dup x := by
  have hf : x * (x - 81) * (x - 256) ≠ 0 := hy ▸ pow_ne_zero _ hy0
  have hx := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hf).1).1
  have h81 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hf).1).2
  have h256 := (mul_ne_zero_iff.mp hf).2
  obtain ⟨p, hp⟩ := (original_square hx hy).exists_sq
  have hp0 : p ≠ 0 := fun eq => hx (by simp [hp, eq])
  obtain ⟨z, w, hz, hw, hxz, hx1⟩ := to_dual hp hp0 hy
  obtain ⟨d, hsf, hd, hc, t, ht⟩ :=
    quartic_of_point (a := 674) (b := 30625) (x := z) (y := w) hz (by norm_num; linear_combination hw)
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast fun eq : d = 0 => hz (by simp [ht, eq])
  have ht0 : t ≠ 0 := fun eq => hz (by simp [ht, eq])
  let r := (z + 175) / (2 * (d : ℚ) * t)
  let s := (z - 175) / (2 * (d : ℚ) * t)
  have hr : x - 81 = (d : ℚ) * r ^ 2 := by
    rw [hx1]
    dsimp [r]
    rw [ht]
    field_simp
    norm_num
  have hs : x - 256 = (d : ℚ) * s ^ 2 := by
    rw [show x - 256 = (z - 175) ^ 2 / (4 * z) by rw [hxz]; field_simp; ring]
    dsimp [s]
    rw [ht]
    field_simp
    norm_num
  have hr0 : r ≠ 0 := fun eq => h81 (by simp [hr, eq])
  have hs0 : s ≠ 0 := fun eq => h256 (by simp [hs, eq])
  rcases dual_classes hsf hd hc with hd | hd | hd | hd
  · norm_num [hd] at hr hs
    exact ⟨x, split_of_roots hp hr hs hs0, rfl⟩
  · norm_num [hd] at hr hs
    have hu : Split (20736 / x) := by
      refine split_of_roots (p := 144 / p) (q := 9 * s / p) (r := 16 * r / p) ?_ ?_ ?_ (by positivity)
      · rw [hp]; field_simp; ring
      · rw [show 20736 / x - 81 = -81 * (x - 256) / x by field_simp; ring, hs, hp]
        field_simp
        ring
      · rw [show 20736 / x - 256 = -256 * (x - 81) / x by field_simp; ring, hr, hp]
        field_simp
        ring
    refine ⟨_, hu, dup_congr hu hf ?_⟩
    field_simp
    ring
  · norm_num [hd] at hr hs
    have hu : Split (256 * (x - 81) / (x - 256)) := by
      refine split_of_roots (p := 16 * r / s) (q := 5 * p / s) (r := 80 / s)
        ?_ ?_ ?_ (by positivity)
      · rw [hr, hs]; field_simp; ring
      · rw [show 256 * (x - 81) / (x - 256) - 81 = 175 * x / (x - 256) by field_simp; ring]
        rw [hs, hp]; field_simp; ring
      · rw [show 256 * (x - 81) / (x - 256) - 256 = 44800 / (x - 256) by field_simp; ring]
        rw [hs]; field_simp; ring
    refine ⟨_, hu, dup_congr hu hf ?_⟩
    field_simp
    ring
  · norm_num [hd] at hr hs
    have hu : Split (81 * (x - 256) / (x - 81)) := by
      refine split_of_roots (p := 9 * s / r) (q := 45 / r) (r := 5 * p / r)
        ?_ ?_ ?_ (by positivity)
      · rw [hr, hs]; field_simp; ring
      · rw [show 81 * (x - 256) / (x - 81) - 81 = -14175 / (x - 81) by field_simp; ring]
        rw [hr]; field_simp; ring
      · rw [show 81 * (x - 256) / (x - 81) - 256 = -175 * x / (x - 81) by field_simp; ring]
        rw [hr, hp]; field_simp; ring
    refine ⟨_, hu, dup_congr hu hf ?_⟩
    field_simp
    ring

theorem split_halves {x : ℚ} (hx : Split x) : ∃ u : ℚ, Split u ∧ Dup u = x := by
  obtain ⟨hx256, hx, hx81, hx2⟩ := hx
  obtain ⟨s, hs⟩ := hx.exists_sq
  obtain ⟨r, hr⟩ := hx81.exists_sq
  obtain ⟨q, hq⟩ := hx2.exists_sq
  have hs0 : s ≠ 0 := by intro eq; simp [eq] at hs; linarith
  have hr0 : r ≠ 0 := by intro eq; simp [eq] at hr; linarith
  have hy : eplus x (s * r * q) := by unfold eplus; rw [hr, hq, hs]; ring
  obtain ⟨z, w, hz, hw, hxz, hzr⟩ := to_dual hs hs0 hy
  let t := (z + 175) / (2 * r)
  have ht : z = t ^ 2 := by
    rw [hr] at hzr
    dsimp [t]
    field_simp at hzr ⊢
    linear_combination hzr
  have ht0 : t ≠ 0 := fun eq => hz (by simp [ht, eq])
  have hdisc : (w / t) ^ 2 = (z + 337) ^ 2 - 82944 := by
    rw [div_pow, hw, ← ht]
    field_simp
    ring
  let h := (z + 337 + w / t) / 2
  have hquad : h ^ 2 - (z + 337) * h + 20736 = 0 := by
    dsimp [h]
    linear_combination hdisc / 4
  have hh : h ≠ 0 := by intro eq; norm_num [eq] at hquad
  have hhEq : eplus h (t * h) := by
    unfold eplus
    rw [mul_pow, ← ht]
    linear_combination -h * hquad
  obtain ⟨u, hu, hdup⟩ := split_representative (mul_ne_zero ht0 hh) hhEq
  refine ⟨u, hu, hdup.trans ?_⟩
  rw [hxz, Dup]
  have hprod : h * (h - 81) * (h - 256) = z * h ^ 2 := by
    linear_combination h * hquad
  have square : (h ^ 2 - 20736) ^ 2 = h ^ 2 * (z ^ 2 + 674 * z + 30625) := by
    linear_combination (h ^ 2 + (z + 337) * h + 20736) * hquad
  rw [show 4 * h * (h - 81) * (h - 256) = 4 * (h * (h - 81) * (h - 256)) by ring, hprod, square]
  field_simp

theorem no_split (x : ℚ) : ¬Split x := by
  intro hx
  let P (n : ℕ) := ∃ x : ℚ, Split x ∧ (-padicValRat 2 x).toNat = n
  have hP : ∃ n, P n := ⟨_, x, hx, rfl⟩
  classical
  obtain ⟨a, ha, e⟩ := Nat.find_spec hP
  obtain ⟨u, hu, eq⟩ := split_halves ha
  have lt := dup_valuation hu
  rw [eq, e] at lt
  exact (Nat.not_lt_of_ge (Nat.find_min' hP ⟨u, hu, rfl⟩)) lt

theorem plus_torsion : ∀ x y : ℚ, eplus x y → y = 0 := by
  intro x y heq
  by_contra hy
  obtain ⟨u, hu, _⟩ := split_representative hy heq
  exact no_split u hu

#check slope_exclusion_of_plus_torsion plus_torsion

#print axioms split_representative
#print axioms split_halves
#print axioms plus_torsion

end MagicSquareSecant35
