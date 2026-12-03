import MagicSquareResearch.EdgeDescent
import MagicSquareResearch.ResidualKummer

/-! Primitive integral normalization for a rational pair of residual edge classes. -/

namespace MagicSquareResidualNormalization

open MagicSquareEdgeDescent MagicSquareResidualKummer

private theorem positive_root {x : ℚ} (hx : 0 < x) (h : IsSquare x) :
    ∃ r : ℚ, 0 < r ∧ x = r ^ 2 := by
  obtain ⟨r, hr⟩ := h.exists_sq
  have hn : r ≠ 0 := by intro e; rw [hr, e] at hx; norm_num at hx
  exact ⟨|r|, abs_pos.mpr hn, by rwa [sq_abs]⟩

private theorem paired_classes {x y : ℚ} (hx : 0 < x) (h : IsSquare (x * y)) :
    ∃ (d : ℕ) (a b : ℚ), Squarefree d ∧ x = (d : ℚ) * a ^ 2 ∧ y = (d : ℚ) * b ^ 2 := by
  obtain ⟨d, a, sf, ea⟩ := squarefree_rep hx
  obtain ⟨z, ez⟩ := h.exists_sq
  have ey : y = x * (z / x) ^ 2 := by
    field_simp [hx.ne']
    linear_combination ez
  exact ⟨d, a, a * (z / x), sf, ea, by rw [ey, ea]; ring⟩

private theorem integral_twist {d : ℕ} (sf : Squarefree d) {x : ℤ} {s : ℚ}
    (hx : 0 < (x : ℚ)) (eq : (x : ℚ) = (d : ℚ) * s ^ 2) :
    ∃ a : ℕ, 0 < a ∧ x = (d : ℤ) * (a : ℤ) ^ 2 := by
  obtain ⟨k, hk⟩ := class_dvd sf eq
  have d0 : (d : ℚ) ≠ 0 := by exact_mod_cast sf.ne_zero
  have ksq : IsSquare k := Rat.isSquare_intCast_iff.mp ((isSquare_iff_exists_sq _).mpr ⟨s, by
    have hc : (x : ℚ) = (d : ℚ) * (k : ℚ) := by exact_mod_cast hk
    exact mul_left_cancel₀ d0 (hc.symm.trans eq)⟩)
  obtain ⟨z, hz⟩ := ksq.exists_sq
  have hn : ((z.natAbs : ℕ) : ℤ) ^ 2 = z ^ 2 :=
    Int.natAbs_eq_iff_sq_eq.mp (by simp only [Int.natAbs_natCast])
  have ex : x = (d : ℤ) * (z.natAbs : ℤ) ^ 2 := by rw [hk, hz, hn]
  refine ⟨z.natAbs, Nat.pos_of_ne_zero ?_, ex⟩
  intro h
  have hx' : 0 < x := by exact_mod_cast hx
  rw [ex, h] at hx'
  norm_num at hx'

/-- The four ordinary corner roots determine the least positive common scale.
The positive twisted roots at that scale are integral. -/
theorem normalize {u v : ℚ} (hu : 0 < u) (hv : 0 < v) (huv : u + v < 1)
    (huMinus : IsSquare (1 - u)) (huPlus : IsSquare (1 + u))
    (hvMinus : IsSquare (1 - v)) (hvPlus : IsSquare (1 + v))
    (hab : IsSquare ((1 - u - v) * (1 - u + v)))
    (hcd : IsSquare ((1 + u - v) * (1 + u + v))) :
    ∃ g : Rep, 0 < g.e ∧
      (g.A : ℚ) = (g.e : ℚ) ^ 2 * (1 - u - v) ∧
      (g.B : ℚ) = (g.e : ℚ) ^ 2 * (1 - u + v) ∧
      (g.C : ℚ) = (g.e : ℚ) ^ 2 * (1 + u - v) ∧
      (g.D : ℚ) = (g.e : ℚ) ^ 2 * (1 + u + v) ∧
      g.offsetV = v ∧ 0 < g.cornerRootProduct ∧ g.cornerRootProduct ^ 2 = 1 - u ^ 2 := by
  obtain ⟨r, rp, er⟩ := positive_root (by linarith : 0 < 1 - u) huMinus
  obtain ⟨s, sp, es⟩ := positive_root (by linarith : 0 < 1 + u) huPlus
  obtain ⟨t, tp, et⟩ := positive_root (by linarith : 0 < 1 - v) hvMinus
  obtain ⟨w, wp, ew⟩ := positive_root (by linarith : 0 < 1 + v) hvPlus
  obtain ⟨e, z, he, sc, primitive⟩ := least_scale ![r, s, t, w]
  let n (i : Fin 4) := (z i).natAbs
  have scaled (i : Fin 4) : (n i : ℚ) = (e : ℚ) * (![r, s, t, w] : Fin 4 → ℚ) i := by
    have pos : 0 < (z i : ℚ) := by
      rw [sc i]
      have ep : 0 < (e : ℚ) := by exact_mod_cast he
      apply mul_pos ep
      fin_cases i
      · simpa using rp
      · simpa using sp
      · simpa using tp
      · simpa using wp
    have n_eq : ((n i : ℕ) : ℤ) = z i :=
      Int.natAbs_of_nonneg (by exact_mod_cast pos.le)
    exact (by exact_mod_cast n_eq : (n i : ℚ) = z i).trans (sc i)
  have rsc : (n 0 : ℚ) = (e : ℚ) * r := by simpa using scaled 0
  have ssc : (n 1 : ℚ) = (e : ℚ) * s := by simpa using scaled 1
  have tsc : (n 2 : ℚ) = (e : ℚ) * t := by simpa using scaled 2
  have wsc : (n 3 : ℚ) = (e : ℚ) * w := by simpa using scaled 3
  have ep : 0 < (e : ℚ) := by exact_mod_cast he
  let A : ℤ := (n 0 : ℤ) ^ 2 + (n 2 : ℤ) ^ 2 - (e : ℤ) ^ 2
  let B : ℤ := (n 0 : ℤ) ^ 2 + (n 3 : ℤ) ^ 2 - (e : ℤ) ^ 2
  let C : ℤ := (n 1 : ℤ) ^ 2 + (n 2 : ℤ) ^ 2 - (e : ℤ) ^ 2
  let D : ℤ := (n 1 : ℤ) ^ 2 + (n 3 : ℤ) ^ 2 - (e : ℤ) ^ 2
  have ae : (A : ℚ) = (e : ℚ) ^ 2 * (1 - u - v) := by
    dsimp [A]; push_cast; rw [rsc, tsc, mul_pow, mul_pow, ← er, ← et]; ring
  have be : (B : ℚ) = (e : ℚ) ^ 2 * (1 - u + v) := by
    dsimp [B]; push_cast; rw [rsc, wsc, mul_pow, mul_pow, ← er, ← ew]; ring
  have ce : (C : ℚ) = (e : ℚ) ^ 2 * (1 + u - v) := by
    dsimp [C]; push_cast; rw [ssc, tsc, mul_pow, mul_pow, ← es, ← et]; ring
  have de : (D : ℚ) = (e : ℚ) ^ 2 * (1 + u + v) := by
    dsimp [D]; push_cast; rw [ssc, wsc, mul_pow, mul_pow, ← es, ← ew]; ring
  obtain ⟨d₁, qa, qb, sf₁, ea, eb⟩ := paired_classes (by linarith) hab
  obtain ⟨d₂, qc, qd, sf₂, ec, ed⟩ := paired_classes (by linarith) hcd
  obtain ⟨a, ap, ea'⟩ := integral_twist sf₁ (x := A) (s := (e : ℚ) * qa)
    (by rw [ae]; exact mul_pos (sq_pos_of_ne_zero ep.ne') (by linarith))
    (by rw [ae, ea]; ring)
  obtain ⟨b, _, eb'⟩ := integral_twist sf₁ (x := B) (s := (e : ℚ) * qb)
    (by rw [be]; exact mul_pos (sq_pos_of_ne_zero ep.ne') (by linarith))
    (by rw [be, eb]; ring)
  obtain ⟨c, cp, ec'⟩ := integral_twist sf₂ (x := C) (s := (e : ℚ) * qc)
    (by rw [ce]; exact mul_pos (sq_pos_of_ne_zero ep.ne') (by linarith))
    (by rw [ce, ec]; ring)
  obtain ⟨d, _, ed'⟩ := integral_twist sf₂ (x := D) (s := (e : ℚ) * qd)
    (by rw [de]; exact mul_pos (sq_pos_of_ne_zero ep.ne') (by linarith))
    (by rw [de, ed]; ring)
  have eql : (d₁ : ℚ) * (a : ℚ) ^ 2 = (e : ℚ) ^ 2 * (1 - u - v) := by
    rwa [show (d₁ : ℚ) * (a : ℚ) ^ 2 = (A : ℚ) by exact_mod_cast ea'.symm]
  have eqr : (d₁ : ℚ) * (b : ℚ) ^ 2 = (e : ℚ) ^ 2 * (1 - u + v) := by
    rwa [show (d₁ : ℚ) * (b : ℚ) ^ 2 = (B : ℚ) by exact_mod_cast eb'.symm]
  have eqc : (d₂ : ℚ) * (c : ℚ) ^ 2 = (e : ℚ) ^ 2 * (1 + u - v) := by
    rwa [show (d₂ : ℚ) * (c : ℚ) ^ 2 = (C : ℚ) by exact_mod_cast ec'.symm]
  have eqd : (d₂ : ℚ) * (d : ℚ) ^ 2 = (e : ℚ) ^ 2 * (1 + u + v) := by
    rwa [show (d₂ : ℚ) * (d : ℚ) ^ 2 = (D : ℚ) by exact_mod_cast ed'.symm]
  let g : Rep :=
    { e := e, r := n 0, s := n 1, t := n 2, w := n 3
      a := a, b := b, c := c, h := d, d₁ := d₁, d₂ := d₂
      a_pos := ap, c_pos := cp, sf₁ := sf₁, sf₂ := sf₂
      ab := by
        have h : (d₁ : ℚ) * (a : ℚ) ^ 2 + (d₁ : ℚ) * (b : ℚ) ^ 2 = 2 * (n 0 : ℚ) ^ 2 := by
          rw [eql, eqr, rsc, mul_pow, ← er]; ring
        exact_mod_cast h
      cd := by
        have h : (d₂ : ℚ) * (c : ℚ) ^ 2 + (d₂ : ℚ) * (d : ℚ) ^ 2 = 2 * (n 1 : ℚ) ^ 2 := by
          rw [eqc, eqd, ssc, mul_pow, ← es]; ring
        exact_mod_cast h
      ac := by
        have h : (d₁ : ℚ) * (a : ℚ) ^ 2 + (d₂ : ℚ) * (c : ℚ) ^ 2 = 2 * (n 2 : ℚ) ^ 2 := by
          rw [eql, eqc, tsc, mul_pow, ← et]; ring
        exact_mod_cast h
      bd := by
        have h : (d₁ : ℚ) * (b : ℚ) ^ 2 + (d₂ : ℚ) * (d : ℚ) ^ 2 = 2 * (n 3 : ℚ) ^ 2 := by
          rw [eqr, eqd, wsc, mul_pow, ← ew]; ring
        exact_mod_cast h
      ad := by
        have h : (d₁ : ℚ) * (a : ℚ) ^ 2 + (d₂ : ℚ) * (d : ℚ) ^ 2 = 2 * (e : ℚ) ^ 2 := by
          rw [eql, eqd]; ring
        exact_mod_cast h
      bc := by
        have h : (d₁ : ℚ) * (b : ℚ) ^ 2 + (d₂ : ℚ) * (c : ℚ) ^ 2 = 2 * (e : ℚ) ^ 2 := by
          rw [eqr, eqc]; ring
        exact_mod_cast h
      primitive := by
        intro p hp hpdiv
        apply primitive p hp hpdiv.1
        intro i
        have aux : p ∣ n i := by
          fin_cases i
          · exact hpdiv.2.1
          · exact hpdiv.2.2.1
          · exact hpdiv.2.2.2.1
          · exact hpdiv.2.2.2.2.1
        exact Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using aux) }
  have ga : (g.A : ℚ) = (e : ℚ) ^ 2 * (1 - u - v) := by simpa [g, Rep.A] using eql
  have gb : (g.B : ℚ) = (e : ℚ) ^ 2 * (1 - u + v) := by simpa [g, Rep.B] using eqr
  have gc : (g.C : ℚ) = (e : ℚ) ^ 2 * (1 + u - v) := by simpa [g, Rep.C] using eqc
  have gd : (g.D : ℚ) = (e : ℚ) ^ 2 * (1 + u + v) := by simpa [g, Rep.D] using eqd
  have vg : g.offsetV = v := by
    unfold Rep.offsetV
    rw [ga, gb]
    change ((e : ℚ) ^ 2 * (1 - u + v) - (e : ℚ) ^ 2 * (1 - u - v)) / (2 * (e : ℚ) ^ 2) = v
    field_simp [ep.ne']
    ring
  have rootg : g.cornerRootProduct = r * s := by
    change (n 0 : ℚ) * (n 1 : ℚ) / (e : ℚ) ^ 2 = r * s
    rw [rsc, ssc]
    field_simp [ep.ne']
  refine ⟨g, he, ga, gb, gc, gd, vg, by rw [rootg]; exact mul_pos rp sp, ?_⟩
  rw [rootg, mul_pow, ← er, ← es]
  ring


private theorem num_abs_of_eq_sq {a b : ℚ} (h : a ^ 2 = b ^ 2) :
    a.num.natAbs = b.num.natAbs := by
  have factored : (a - b) * (a + b) = 0 := by linear_combination h
  rcases mul_eq_zero.mp factored with h | h
  · rw [sub_eq_zero.mp h]
  · have eq : a = -b := eq_neg_iff_add_eq_zero.mpr h
    simp [eq]

private theorem unscale_square {e x : ℕ} {a : ℚ} (he : 0 < e)
    (hx : (x : ℚ) = (e : ℚ) ^ 2 * a) (h : IsSquare x) : IsSquare a := by
  obtain ⟨r, hr⟩ := h.exists_sq
  have hr' : (x : ℚ) = (r : ℚ) ^ 2 := by exact_mod_cast hr
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  refine (isSquare_iff_exists_sq a).mpr ⟨(r : ℚ) / e, ?_⟩
  rw [div_pow]
  apply (eq_div_iff (pow_ne_zero _ he')).mpr
  linear_combination hr' - hx

/-- A residual prime must be 1 modulo 8, divide both reduced numerators,
and occur to odd order in the numerator of the offset. -/
theorem full_edges_of_even_common_valuation {u v q : ℚ}
    (hu : 0 < u) (hv : 0 < v) (huv : u + v < 1)
    (huMinus : IsSquare (1 - u)) (huPlus : IsSquare (1 + u))
    (hvMinus : IsSquare (1 - v)) (hvPlus : IsSquare (1 + v))
    (hab : IsSquare ((1 - u - v) * (1 - u + v)))
    (hcd : IsSquare ((1 + u - v) * (1 + u + v)))
    (hq : q ^ 2 = 1 - u ^ 2)
    (even : ∀ p : ℕ, p.Prime → p % 8 = 1 → p ∣ Nat.gcd v.num.natAbs q.num.natAbs →
      Even (padicValNat p v.num.natAbs)) :
    IsSquare (1 - u - v) ∧ IsSquare (1 - u + v) ∧
      IsSquare (1 + u - v) ∧ IsSquare (1 + u + v) := by
  obtain ⟨g, he, ga, gb, gc, gd, vg, _, rootg⟩ :=
    normalize hu hv huv huMinus huPlus hvMinus hvPlus hab hcd
  have shared := g.normalized_support_gcd
  rw [vg, num_abs_of_eq_sq (rootg.trans hq.symm)] at shared
  have one : g.d₁ * g.d₂ = 1 := by
    by_contra hn
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
    have common := hpd.trans shared
    have noDen : ¬p ∣ v.den := by
      intro hd
      have h := Nat.dvd_gcd (common.trans (Nat.gcd_dvd_left _ _)) hd
      rw [v.reduced.gcd_eq_one] at h
      exact hp.ne_one (Nat.dvd_one.mp h)
    have val : padicValRat p v = (padicValNat p v.num.natAbs : ℤ) := by
      change (↑(padicValNat p v.num.natAbs) : ℤ) - ↑(padicValNat p v.den) = _
      rw [padicValNat.eq_zero_of_not_dvd noDen]
      simp
    have impossible (h8 : p % 8 = 1) {x : ℚ}
        (odd : padicValRat p g.offsetV = 1 + 2 * padicValRat p x) : False := by
      obtain ⟨k, hk⟩ := even p hp h8 common
      rw [vg, val] at odd
      omega
    rcases hp.dvd_mul.mp hpd with h | h
    · exact impossible (g.prime_d₁_residues hp h).1 (g.prime_d₁_offset_valuation hp h).1
    · exact impossible (g.prime_d₂_residues hp h).1 (g.prime_d₂_offset_valuation hp h).1
  have product_dvd : g.d₁ * g.d₂ ∣ 1 := by rw [one]
  have d₁ : g.d₁ = 1 := Nat.dvd_one.mp ((dvd_mul_right _ _).trans product_dvd)
  have d₂ : g.d₂ = 1 := Nat.dvd_one.mp ((dvd_mul_left _ _).trans product_dvd)
  exact ⟨unscale_square he ga ⟨g.a, by simp [Rep.A, d₁, pow_two]⟩,
    unscale_square he gb ⟨g.b, by simp [Rep.B, d₁, pow_two]⟩,
    unscale_square he gc ⟨g.c, by simp [Rep.C, d₂, pow_two]⟩,
    unscale_square he gd ⟨g.h, by simp [Rep.D, d₂, pow_two]⟩⟩

theorem full_edges_of_gcd_one {u v q : ℚ}
    (hu : 0 < u) (hv : 0 < v) (huv : u + v < 1)
    (huMinus : IsSquare (1 - u)) (huPlus : IsSquare (1 + u))
    (hvMinus : IsSquare (1 - v)) (hvPlus : IsSquare (1 + v))
    (hab : IsSquare ((1 - u - v) * (1 - u + v)))
    (hcd : IsSquare ((1 + u - v) * (1 + u + v)))
    (hq : q ^ 2 = 1 - u ^ 2) (hg : Nat.gcd v.num.natAbs q.num.natAbs = 1) :
    IsSquare (1 - u - v) ∧ IsSquare (1 - u + v) ∧
      IsSquare (1 + u - v) ∧ IsSquare (1 + u + v) := by
  apply full_edges_of_even_common_valuation hu hv huv huMinus huPlus hvMinus hvPlus hab hcd hq
  intro p hp _ hd
  rw [hg] at hd
  exact (hp.ne_one (Nat.dvd_one.mp hd)).elim

#print axioms normalize
#print axioms full_edges_of_even_common_valuation
#print axioms full_edges_of_gcd_one

end MagicSquareResidualNormalization
