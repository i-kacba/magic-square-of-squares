import MagicSquareResearch.Descent195Classes
import MagicSquareResearch.Descent195Dyadic

/-! Explicit halving modulo the three fractional-linear translations. -/

namespace MagicSquareDescent195

theorem original_square {x y : ℚ} (hx : x ≠ 0)
    (hy : y ^ 2 = x * (x - 1) * (x - 625)) : IsSquare x := by
  have xpos : 0 < x := by
    by_contra! h
    have neg : x < 0 := lt_of_le_of_ne h hx
    have prodneg : x * (x - 1) * (x - 625) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg neg (by linarith)) (by linarith)
    nlinarith only [prodneg, hy, sq_nonneg y]
  obtain ⟨d, hsf, hd, hc, q, eq⟩ :=
    quartic_of_point (a := -626) (b := 625) (x := x) (y := y) hx (by norm_num; linear_combination hy)
  have dp : 0 < d := by
    have hpos : 0 < (d : ℚ) := by
      by_contra! hn
      rw [eq] at xpos
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg q))) xpos
    exact_mod_cast hpos
  have done := original_class dp hsf hd hc
  exact (isSquare_iff_exists_sq x).mpr ⟨q, by simpa [done] using eq⟩

private theorem to_dual {x y s : ℚ} (hs : x = s ^ 2) (hs0 : s ≠ 0)
    (hy : y ^ 2 = x * (x - 1) * (x - 625)) :
    ∃ z w : ℚ, z ≠ 0 ∧ w ^ 2 = z * (z + 144) * (z + 169) ∧
      x = z + 313 + 24336 / z ∧ x - 1 = (z + 156) ^ 2 / z := by
  let z := (x - 313 + y / s) / 2
  have hv : (y / s) ^ 2 = (x - 313) ^ 2 - 97344 := by
    rw [div_pow, hy, ← hs]
    have hx : x ≠ 0 := hs ▸ pow_ne_zero _ hs0
    field_simp
    ring
  have hquad : z ^ 2 - (x - 313) * z + 24336 = 0 := by
    dsimp [z]
    linear_combination hv / 4
  have hz : z ≠ 0 := by intro eq; norm_num [eq] at hquad
  have hxz : x = z + 313 + 24336 / z := by
    field_simp
    linear_combination -hquad
  refine ⟨z, s * z, hz, ?_, hxz, ?_⟩
  · rw [mul_pow, ← hs]
    linear_combination -z * hquad
  · field_simp
    linear_combination -hquad

private theorem split_of_roots {x p q r : ℚ} (hp : x = p ^ 2)
    (hq : x - 1 = q ^ 2) (hr : x - 625 = r ^ 2) (hr0 : r ≠ 0) : Split x := by
  refine ⟨?_, (isSquare_iff_exists_sq _).mpr ⟨p, hp⟩,
    (isSquare_iff_exists_sq _).mpr ⟨q, hq⟩, (isSquare_iff_exists_sq _).mpr ⟨r, hr⟩⟩
  nlinarith only [hr, sq_pos_of_ne_zero hr0]

private theorem dup_congr {u x : ℚ} (hu : Split u)
    (hx : x * (x - 1) * (x - 625) ≠ 0)
    (h : (u ^ 2 - 625) ^ 2 * (4 * x * (x - 1) * (x - 625)) =
      (x ^ 2 - 625) ^ 2 * (4 * u * (u - 1) * (u - 625))) : Dup u = Dup x := by
  have up := hu.1
  have dx : (4 : ℚ) * x * (x - 1) * (x - 625) ≠ 0 := by
    rw [show (4 : ℚ) * x * (x - 1) * (x - 625) = 4 * (x * (x - 1) * (x - 625)) by ring]
    exact mul_ne_zero (by norm_num) hx
  have du : (4 : ℚ) * u * (u - 1) * (u - 625) ≠ 0 := by
    have hu0 : 0 < u := by linarith
    have hu1 : 0 < u - 1 := by linarith
    have hu625 : 0 < u - 625 := by linarith
    positivity
  exact (div_eq_div_iff du dx).mpr h

theorem split_representative {x y : ℚ} (hy0 : y ≠ 0)
    (hy : y ^ 2 = x * (x - 1) * (x - 625)) :
    ∃ u : ℚ, Split u ∧ Dup u = Dup x := by
  have hf : x * (x - 1) * (x - 625) ≠ 0 := hy ▸ pow_ne_zero _ hy0
  have hx := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hf).1).1
  have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hf).1).2
  have h625 := (mul_ne_zero_iff.mp hf).2
  obtain ⟨p, hp⟩ := (isSquare_iff_exists_sq x).mp (original_square hx hy)
  have hp0 : p ≠ 0 := fun eq => hx (by simp [hp, eq])
  obtain ⟨z, w, hz, hw, hxz, hx1⟩ := to_dual hp hp0 hy
  obtain ⟨d, hsf, hd, hc, t, ht⟩ :=
    quartic_of_point (a := 313) (b := 24336) (x := z) (y := w) hz (by norm_num; linear_combination hw)
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast fun eq : d = 0 => hz (by simp [ht, eq])
  have ht0 : t ≠ 0 := fun eq => hz (by simp [ht, eq])
  let r := (z + 156) / ((d : ℚ) * t)
  let s := (z - 156) / ((d : ℚ) * t)
  have hr : x - 1 = (d : ℚ) * r ^ 2 := by
    rw [hx1]
    dsimp [r]
    rw [ht]
    field_simp
  have hs : x - 625 = (d : ℚ) * s ^ 2 := by
    rw [show x - 625 = (z - 156) ^ 2 / z by rw [hxz]; field_simp; ring]
    dsimp [s]
    rw [ht]
    field_simp
  have hr0 : r ≠ 0 := fun eq => h1 (by simp [hr, eq])
  have hs0 : s ≠ 0 := fun eq => h625 (by simp [hs, eq])
  rcases dual_classes hsf hd hc with hd | hd | hd | hd
  · norm_num [hd] at hr hs
    exact ⟨x, split_of_roots hp hr hs hs0, rfl⟩
  · norm_num [hd] at hr hs
    have hu : Split (625 / x) := by
      refine split_of_roots (p := 25 / p) (q := s / p) (r := 25 * r / p) ?_ ?_ ?_ (by positivity)
      · rw [hp]; field_simp; ring
      · rw [show 625 / x - 1 = -(x - 625) / x by field_simp; ring, hs, hp]
        field_simp
      · rw [show 625 / x - 625 = -625 * (x - 1) / x by field_simp; ring, hr, hp]
        field_simp
        ring
    refine ⟨_, hu, dup_congr hu hf ?_⟩
    field_simp
    ring
  · norm_num [hd] at hr hs
    have hu : Split (625 * (x - 1) / (x - 625)) := by
      refine split_of_roots (p := 25 * r / s) (q := 4 * p / s) (r := 100 / s)
        ?_ ?_ ?_ (by positivity)
      · rw [hr, hs]; field_simp; ring
      · rw [show 625 * (x - 1) / (x - 625) - 1 = 624 * x / (x - 625) by field_simp; ring]
        rw [hs, hp]; field_simp; ring
      · rw [show 625 * (x - 1) / (x - 625) - 625 = 390000 / (x - 625) by field_simp; ring]
        rw [hs]; field_simp; ring
    refine ⟨_, hu, dup_congr hu hf ?_⟩
    field_simp
    ring
  · norm_num [hd] at hr hs
    have hu : Split ((x - 625) / (x - 1)) := by
      refine split_of_roots (p := s / r) (q := 4 / r) (r := 4 * p / r)
        ?_ ?_ ?_ (by positivity)
      · rw [hr, hs]; field_simp
      · rw [show (x - 625) / (x - 1) - 1 = -624 / (x - 1) by field_simp; ring]
        rw [hr]; field_simp; ring
      · rw [show (x - 625) / (x - 1) - 625 = -624 * x / (x - 1) by field_simp; ring]
        rw [hr, hp]; field_simp; ring
    refine ⟨_, hu, dup_congr hu hf ?_⟩
    field_simp
    ring

theorem split_halves {x : ℚ} (hx : Split x) : ∃ u : ℚ, Split u ∧ Dup u = x := by
  obtain ⟨hx625, hx, hx1, hx2⟩ := hx
  obtain ⟨s, hs⟩ := (isSquare_iff_exists_sq x).mp hx
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq (x - 1)).mp hx1
  obtain ⟨q, hq⟩ := (isSquare_iff_exists_sq (x - 625)).mp hx2
  have hs0 : s ≠ 0 := by intro eq; simp [eq] at hs; linarith
  have hr0 : r ≠ 0 := by intro eq; simp [eq] at hr; linarith
  have hy : (s * r * q) ^ 2 = x * (x - 1) * (x - 625) := by rw [hr, hq, hs]; ring
  obtain ⟨z, w, hz, hw, hxz, hzr⟩ := to_dual hs hs0 hy
  let t := (z + 156) / r
  have ht : z = t ^ 2 := by
    rw [hr] at hzr
    dsimp [t]
    field_simp at hzr ⊢
    linear_combination hzr
  have ht0 : t ≠ 0 := fun eq => hz (by simp [ht, eq])
  have hdisc : (4 * w / t) ^ 2 = (4 * z + 626) ^ 2 - 2500 := by
    rw [div_pow, mul_pow, hw, ← ht]
    field_simp
    ring
  let h := (4 * z + 626 + 4 * w / t) / 2
  have hquad : h ^ 2 - (4 * z + 626) * h + 625 = 0 := by
    dsimp [h]
    linear_combination hdisc / 4
  have hh : h ≠ 0 := by intro eq; norm_num [eq] at hquad
  have hhEq : (2 * t * h) ^ 2 = h * (h - 1) * (h - 625) := by
    rw [mul_pow, mul_pow, ← ht]
    linear_combination -h * hquad
  obtain ⟨u, hu, hdup⟩ := split_representative (by positivity : 2 * t * h ≠ 0) hhEq
  refine ⟨u, hu, hdup.trans ?_⟩
  rw [hxz, Dup]
  have hprod : h * (h - 1) * (h - 625) = 4 * z * h ^ 2 := by
    linear_combination h * hquad
  rw [show 4 * h * (h - 1) * (h - 625) = 4 * (h * (h - 1) * (h - 625)) by ring, hprod]
  field_simp
  linear_combination (h ^ 2 + (4 * z + 626) * h + 625) * hquad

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

theorem cremona195 : MagicSquareCorner.Cremona195 := by
  apply cremona_of_split_model
  intro x y heq
  by_contra hy
  obtain ⟨u, hu, _⟩ := split_representative hy heq
  exact no_split u hu

#check MagicSquareCorner.grid_corner_numerators cremona195

#print axioms original_square
#print axioms split_representative
#print axioms split_halves
#print axioms cremona195

end MagicSquareDescent195
