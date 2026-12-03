import MagicSquareResearch.Center
import Mathlib.Analysis.Real.Sqrt

/-! A quadratic norm bound from the three progressions through the smallest cell. -/

namespace MagicSquareCenter.SmallestRootNorm

/-- The noninitial roots of a square progression starting at `u²` with step `d`. -/
structure Progression (u : ℕ) (d : ℤ) (m n : ℕ) : Prop where
  middle : (m : ℤ)^2 = (u : ℤ)^2 + d
  last : (n : ℤ)^2 = (u : ℤ)^2 + 2*d

noncomputable def residual (m n : ℕ) : ℝ :=
  ((n : ℝ) - Real.sqrt 2 * (m : ℝ))^2

private noncomputable def denominator (m n : ℕ) : ℝ :=
  ((n : ℝ) + Real.sqrt 2 * (m : ℝ))^2

private theorem sqrt_two_sq : (Real.sqrt 2)^2 = 2 :=
  Real.sq_sqrt (by norm_num)

private theorem progression_residual {u m n : ℕ} {d : ℤ} (hu : 0 < u) (hd : 0 < d)
    (h : Progression u d m n) :
    residual m n * denominator m n = (u : ℝ)^4 ∧
    0 < residual m n ∧ residual m n < (u : ℝ)^2 ∧ 8*(d : ℝ) < denominator m n := by
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hm : (m : ℝ)^2 = (u : ℝ)^2 + (d : ℝ) := by exact_mod_cast h.middle
  have hn : (n : ℝ)^2 = (u : ℝ)^2 + 2*(d : ℝ) := by exact_mod_cast h.last
  have factor : ((n : ℝ) - Real.sqrt 2 * (m : ℝ)) *
      ((n : ℝ) + Real.sqrt 2 * (m : ℝ)) = -(u : ℝ)^2 := by
    calc
      _ = (n : ℝ)^2 - (Real.sqrt 2)^2 * (m : ℝ)^2 := by ring
      _ = _ := by rw [sqrt_two_sq]; linarith only [hm, hn]
  have prod : residual m n * denominator m n = (u : ℝ)^4 := by
    unfold residual denominator
    rw [← mul_pow, factor]
    ring
  have hD : (u : ℝ)^2 < denominator m n := by
    have hle : (n : ℝ) ≤ (n : ℝ) + Real.sqrt 2 * (m : ℝ) :=
      le_add_of_nonneg_right (by positivity)
    have hs := pow_le_pow_left₀ (show 0 ≤ (n : ℝ) by positivity) hle 2
    exact (show (u : ℝ)^2 < (n : ℝ)^2 by linarith only [hn, hd']).trans_le hs
  have hposD : 0 < denominator m n := (sq_pos_of_pos hu').trans hD
  have hR : 0 < residual m n := by
    rw [show residual m n = (u : ℝ)^4 / denominator m n from
      (eq_div_iff hposD.ne').mpr prod]
    positivity
  have hsmall : residual m n < (u : ℝ)^2 := by
    by_contra! hle
    have h₁ := mul_le_mul_of_nonneg_right hle hposD.le
    have h₂ := mul_lt_mul_of_pos_left hD (sq_pos_of_pos hu')
    nlinarith only [h₁, h₂, prod]
  have hsum : denominator m n + residual m n =
      2*(n : ℝ)^2 + 4*(m : ℝ)^2 := by
    unfold denominator residual
    calc
      _ = 2*(n : ℝ)^2 + 2*(Real.sqrt 2)^2*(m : ℝ)^2 := by ring
      _ = _ := by rw [sqrt_two_sq]; ring
  exact ⟨prod, hR, hsmall, by linarith only [hsum, hsmall, hm, hn, sq_pos_of_pos hu']⟩

private theorem root_le {m n : ℕ} (h : (m : ℝ)^2 ≤ (n : ℝ)^2) :
    (m : ℝ) ≤ (n : ℝ) := by
  by_contra! h'
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ h' (by positivity) (by decide : (2 : ℕ) ≠ 0))

private theorem root_lt {m n : ℕ} (h : (m : ℝ)^2 < (n : ℝ)^2) :
    (m : ℝ) < (n : ℝ) := by
  by_contra! h'
  exact (not_le_of_gt h) (pow_le_pow_left₀ (by positivity) h' 2)

private theorem denominator_lt {u m n M N : ℕ} {d D : ℤ}
    (h : Progression u d m n) (h' : Progression u D M N) (hlt : d < D) :
    denominator m n < denominator M N := by
  have hm : (m : ℝ)^2 = (u : ℝ)^2 + (d : ℝ) := by exact_mod_cast h.middle
  have hn : (n : ℝ)^2 = (u : ℝ)^2 + 2*(d : ℝ) := by exact_mod_cast h.last
  have hM : (M : ℝ)^2 = (u : ℝ)^2 + (D : ℝ) := by exact_mod_cast h'.middle
  have hN : (N : ℝ)^2 = (u : ℝ)^2 + 2*(D : ℝ) := by exact_mod_cast h'.last
  have hd : (d : ℝ) < (D : ℝ) := by exact_mod_cast hlt
  have hm' : (m : ℝ) ≤ (M : ℝ) := root_le (by linarith only [hm, hM, hd])
  have hn' : (n : ℝ) < (N : ℝ) := root_lt (by linarith only [hn, hN, hd])
  have hs := add_lt_add_of_lt_of_le hn'
    (mul_le_mul_of_nonneg_left hm' (Real.sqrt_nonneg 2))
  exact pow_lt_pow_left₀ hs (by positivity) (by decide : (2 : ℕ) ≠ 0)

private theorem residual_lt_of_step {u m n M N : ℕ} {d D : ℤ}
    (hu : 0 < u) (hd : 0 < d) (hlt : d < D)
    (h : Progression u d m n) (h' : Progression u D M N) :
    residual M N < residual m n := by
  obtain ⟨prod, hR, _, _⟩ := progression_residual hu hd h
  obtain ⟨prod', _, _, _⟩ := progression_residual hu (hd.trans hlt) h'
  by_contra! hge
  have h₁ := mul_le_mul_of_nonneg_right hge
    (show 0 ≤ denominator M N by unfold denominator; positivity)
  have h₂ := mul_lt_mul_of_pos_left (denominator_lt h h' hlt) hR
  linarith only [prod, prod', h₁, h₂]

private theorem residual_expansion {u m n : ℕ} {d : ℤ} (h : Progression u d m n) :
    residual m n = 3*(u : ℝ)^2 + 4*(d : ℝ) - 2*Real.sqrt 2*((n : ℝ)*(m : ℝ)) := by
  have hm : (m : ℝ)^2 = (u : ℝ)^2 + (d : ℝ) := by exact_mod_cast h.middle
  have hn : (n : ℝ)^2 = (u : ℝ)^2 + 2*(d : ℝ) := by exact_mod_cast h.last
  unfold residual
  calc
    _ = (n : ℝ)^2 + (Real.sqrt 2)^2*(m : ℝ)^2 -
        2*Real.sqrt 2*((n : ℝ)*(m : ℝ)) := by ring
    _ = _ := by rw [sqrt_two_sq]; linarith only [hm, hn]

/-- The three actual progressions give a positive integral norm, a bound for
the residual, and a polynomial upper bound on the smaller step. -/
theorem three_progression_norm {u mx nx my ny mz nz : ℕ} {x y : ℤ}
    (hu : 0 < u) (hx : 0 < x) (hxy : x ≤ y)
    (px : Progression u x mx nx) (py : Progression u y my ny)
    (pz : Progression u (x+y) mz nz) :
    let R := residual mx nx + residual my ny - residual mz nz
    let S : ℤ := (nx : ℤ)*mx + (ny : ℤ)*my - (nz : ℤ)*mz
    let N : ℤ := 9*(u : ℤ)^4 - 8*S^2
    0 < R ∧ R < 2*(u : ℝ)^2 ∧ R*(6*(u : ℝ)^2-R) = (N : ℝ) ∧
      1 ≤ N ∧ 1/(6*(u : ℝ)^2) < R ∧ R < (u : ℝ)^4/(4*(x : ℝ)) ∧
      2*x < 3*(u : ℤ)^6 := by
  let R := residual mx nx + residual my ny - residual mz nz
  let S : ℤ := (nx : ℤ)*mx + (ny : ℤ)*my - (nz : ℤ)*mz
  let N : ℤ := 9*(u : ℤ)^4 - 8*S^2
  change 0 < R ∧ R < 2*(u : ℝ)^2 ∧ R*(6*(u : ℝ)^2-R) = (N : ℝ) ∧
      1 ≤ N ∧ 1/(6*(u : ℝ)^2) < R ∧ R < (u : ℝ)^4/(4*(x : ℝ)) ∧
      2*x < 3*(u : ℤ)^6
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hy := hx.trans_le hxy
  obtain ⟨prod, hrx, hrxsmall, hDx⟩ := progression_residual hu hx px
  obtain ⟨_, hrz, _, _⟩ := progression_residual hu (add_pos hx hy) pz
  have hyz := residual_lt_of_step hu hy (show y < x+y by omega) py pz
  have hyx : residual my ny ≤ residual mx nx := by
    rcases lt_or_eq_of_le hxy with hlt | heq
    · exact (residual_lt_of_step hu hx hlt px py).le
    · subst y
      have hm : mx = my := by
        have h : (mx : ℝ)^2 = (my : ℝ)^2 := by exact_mod_cast (px.middle.trans py.middle.symm)
        exact_mod_cast le_antisymm (root_le h.le) (root_le h.ge)
      have hn : nx = ny := by
        have h : (nx : ℝ)^2 = (ny : ℝ)^2 := by exact_mod_cast (px.last.trans py.last.symm)
        exact_mod_cast le_antisymm (root_le h.le) (root_le h.ge)
      simp [hm, hn]
  have hR : 0 < R := by dsimp [R]; linarith only [hrx, hyz]
  have hRx : R < 2*residual mx nx := by dsimp [R]; linarith only [hrz, hyx]
  have hRsmall : R < 2*(u : ℝ)^2 := by linarith only [hRx, hrxsmall]
  have hRform : R = 3*(u : ℝ)^2 - 2*Real.sqrt 2*(S : ℝ) := by
    dsimp [R, S]
    push_cast
    have hz := residual_expansion pz
    push_cast at hz
    linear_combination residual_expansion px + residual_expansion py - hz
  have hnorm : R*(6*(u : ℝ)^2-R) = (N : ℝ) := by
    rw [hRform]
    dsimp [N]
    push_cast
    calc
      _ = 9*(u : ℝ)^4 - 4*(Real.sqrt 2)^2*(S : ℝ)^2 := by ring
      _ = _ := by rw [sqrt_two_sq]; ring
  have hN : 1 ≤ N := by
    have hpos : 0 < (N : ℝ) := by
      rw [← hnorm]
      exact mul_pos hR (by nlinarith only [hRsmall, sq_pos_of_pos hu'])
    have : 0 < N := by exact_mod_cast hpos
    omega
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlow : 1 < 6*(u : ℝ)^2*R := by
    nlinarith only [hN', hnorm, sq_pos_of_pos hR]
  have hhigh : R*(4*(x : ℝ)) < (u : ℝ)^4 := by
    have h₁ := mul_lt_mul_of_pos_right hRx (show 0 < 4*(x : ℝ) by positivity)
    have h₂ := mul_lt_mul_of_pos_left hDx hrx
    linarith only [h₁, h₂, prod]
  refine ⟨hR, hRsmall, hnorm, hN, (div_lt_iff₀ (by positivity)).mpr ?_,
    (lt_div_iff₀ (by positivity)).mpr hhigh, ?_⟩
  · simpa only [mul_comm R] using hlow
  · have h₁ := mul_lt_mul_of_pos_right hlow hx'
    have h₂ := mul_lt_mul_of_pos_right hhigh (sq_pos_of_pos hu')
    exact_mod_cast (show 2*(x : ℝ) < 3*(u : ℝ)^6 by nlinarith only [h₁, h₂])

/-- An opposite pair of positive squares forces a cubic lower bound on its offset. -/
theorem opposite_step_bound {e : ℕ} {x : ℤ} (he : 0 < e) (hx : 0 < x)
    (lo : PositiveSquare ((e : ℤ)^2-x)) (hi : PositiveSquare ((e : ℤ)^2+x)) :
    3*(e : ℤ)^3 < x^2 := by
  obtain ⟨htpos, t, ht⟩ := lo
  obtain ⟨_, v, hv⟩ := hi
  have ht0 : 0 < (t : ℤ) := by
    by_contra! h
    have hz : (t : ℤ) = 0 := le_antisymm h (by positivity)
    rw [ht, hz] at htpos
    norm_num at htpos
  have htv : (t : ℤ) < v := by
    by_contra! h
    have hsq := pow_le_pow_left₀ (show 0 ≤ (v : ℤ) by positivity) h 2
    linarith only [ht, hv, hx, hsq]
  have hsum : (t : ℤ)^2 + (v : ℤ)^2 = 2*(e : ℤ)^2 := by linarith only [ht, hv]
  have square_mod_two (z : ℤ) : z^2 % 2 = z % 2 := by
    rw [pow_two, Int.mul_emod]
    rcases (show z % 2 = 0 ∨ z % 2 = 1 by omega) with hz | hz <;> rw [hz] <;> norm_num
  have hparity : (v : ℤ) % 2 = (t : ℤ) % 2 := by
    have h := congrArg (fun z : ℤ => z % 2) hsum
    change ((t : ℤ)^2 + (v : ℤ)^2) % 2 = (2*(e : ℤ)^2) % 2 at h
    rw [Int.add_emod, square_mod_two, square_mod_two] at h
    omega
  let X := ((v : ℤ)+t)/2
  let Y := ((v : ℤ)-t)/2
  have hX : (v : ℤ)+t = 2*X := by dsimp [X]; omega
  have hY : (v : ℤ)-t = 2*Y := by dsimp [Y]; omega
  have hYpos : 0 < Y := by omega
  have hYX : Y < X := by omega
  have hv' : (v : ℤ) = X+Y := by omega
  have ht' : (t : ℤ) = X-Y := by omega
  rw [hv'] at hv
  rw [ht'] at ht
  have hcircle : X^2+Y^2 = (e : ℤ)^2 := by nlinarith only [ht, hv]
  have hstep : x = 2*X*Y := by nlinarith only [ht, hv]
  have hXe : X < (e : ℤ) := by
    by_contra! h
    have hs := pow_le_pow_left₀ (show 0 ≤ (e : ℤ) by positivity) h 2
    nlinarith only [hcircle, hs, sq_pos_of_pos hYpos]
  have hXX : (e : ℤ)^2 < 2*X^2 := by
    have hs := pow_lt_pow_left₀ hYX hYpos.le (by decide : (2 : ℕ) ≠ 0)
    linarith only [hcircle, hs]
  have heX : (e : ℤ) < 2*X := by
    by_contra! h
    have hs := pow_le_pow_left₀ (show 0 ≤ 2*X by omega) h 2
    nlinarith only [hs, hXX, sq_nonneg X]
  have hYY : 3*(e : ℤ) < 2*Y^2 := by
    have hs := mul_le_mul_of_nonneg_right (show 1 ≤ (e : ℤ)-X by omega)
      (show 0 ≤ (e : ℤ)+X by omega)
    nlinarith only [hcircle, heX, hs]
  have h₁ := mul_lt_mul_of_pos_right hXX (show 0 < 2*Y^2 by positivity)
  have h₂ := mul_lt_mul_of_pos_left hYY
    (sq_pos_of_pos (show 0 < (e : ℤ) by exact_mod_cast he))
  rw [hstep]
  nlinarith only [h₁, h₂]

private theorem cell_at {c a b : ℤ} (i j : ℤ)
    (hi : i = -1 ∨ i = 0 ∨ i = 1) (hj : j = -1 ∨ j = 0 ∨ j = 1) :
    ∃ r s : Fin 3, grid c a b r s = c + i*a + j*b := by
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact ⟨0, 1, by simp [grid]; ring⟩
  · exact ⟨2, 2, by simp [grid]; ring⟩
  · exact ⟨1, 0, by simp [grid]; ring⟩
  · exact ⟨2, 0, by simp [grid]; ring⟩
  · exact ⟨1, 1, by simp [grid]⟩
  · exact ⟨0, 2, by simp [grid]⟩
  · exact ⟨1, 2, by simp [grid]; ring⟩
  · exact ⟨0, 0, by simp [grid]⟩
  · exact ⟨2, 1, by simp [grid]⟩

private theorem cell_at_abs {c a b : ℤ} (i j : ℤ)
    (hi : i = -1 ∨ i = 0 ∨ i = 1) (hj : j = -1 ∨ j = 0 ∨ j = 1) :
    ∃ r s : Fin 3, grid c a b r s = c + i*|a| + j*|b| := by
  have opp {k : ℤ} (h : k = -1 ∨ k = 0 ∨ k = 1) :
      -k = -1 ∨ -k = 0 ∨ -k = 1 := by omega
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · simpa only [abs_of_nonneg ha, abs_of_nonneg hb] using cell_at (c:=c) (a:=a) (b:=b) i j hi hj
  · simpa only [abs_of_nonneg ha, abs_of_nonpos hb, neg_mul, mul_neg] using
      cell_at (c:=c) (a:=a) (b:=b) i (-j) hi (opp hj)
  · simpa only [abs_of_nonpos ha, abs_of_nonneg hb, neg_mul, mul_neg] using
      cell_at (c:=c) (a:=a) (b:=b) (-i) j (opp hi) hj
  · simpa only [abs_of_nonpos ha, abs_of_nonpos hb, neg_mul, mul_neg] using
      cell_at (c:=c) (a:=a) (b:=b) (-i) (-j) (opp hi) (opp hj)

private theorem progression_of_squares {u : ℕ} {d : ℤ}
    (hm : PositiveSquare ((u : ℤ)^2+d)) (hn : PositiveSquare ((u : ℤ)^2+2*d)) :
    ∃ m n : ℕ, Progression u d m n := by
  obtain ⟨_, m, hm⟩ := hm
  obtain ⟨_, n, hn⟩ := hn
  exact ⟨m, n, hm.symm, hn.symm⟩

/-- Full bridge to the centered magic grid. The attained minimum is
`e² - |a| - |b|`, and the two bounds use the smaller inward step. -/
theorem grid_smallest_root_bound {e : ℕ} {a b : ℤ} (he : 0 < e)
    (ha : a ≠ 0) (hb : b ≠ 0) (sq : ∀ i j, PositiveSquare (grid ((e : ℤ)^2) a b i j)) :
    ∃ u : ℕ, 1 < u ∧ (e : ℤ)^2 - |a| - |b| = (u : ℤ)^2 ∧
      (∃ i j, grid ((e : ℤ)^2) a b i j = (u : ℤ)^2) ∧
      (∀ i j, (u : ℤ)^2 ≤ grid ((e : ℤ)^2) a b i j) ∧
      2*min |a| |b| < 3*(u : ℤ)^6 ∧ 3*(e : ℤ)^3 < (min |a| |b|)^2 ∧
      4*e^3 < 3*u^12 ∧ e < u^4 := by
  let c := (e : ℤ)^2
  have sample (i j : ℤ) (hi : i = -1 ∨ i = 0 ∨ i = 1) (hj : j = -1 ∨ j = 0 ∨ j = 1) :
      PositiveSquare (c+i*|a|+j*|b|) := by
    obtain ⟨r, s, h⟩ := cell_at_abs (c:=c) (a:=a) (b:=b) i j hi hj
    exact h ▸ sq r s
  obtain ⟨r, s, hrs⟩ := cell_at_abs (c:=c) (a:=a) (b:=b) (-1) (-1) (by omega) (by omega)
  rw [show c+(-1)*|a|+(-1)*|b| = c-|a|-|b| by ring] at hrs
  obtain ⟨hpos, u, hu⟩ := sq r s
  change 0 < grid c a b r s at hpos
  change grid c a b r s = (u : ℤ)^2 at hu
  rw [hrs] at hu hpos
  have hu0 : 0 < u := by
    by_contra! h
    have hz : u = 0 := by omega
    rw [hu, hz] at hpos
    norm_num at hpos
  have hmin (i j : Fin 3) : (u : ℤ)^2 ≤ grid c a b i j := by
    rw [← hu]
    have h₁ := le_abs_self a
    have h₂ := neg_abs_le a
    have h₃ := le_abs_self b
    have h₄ := neg_abs_le b
    fin_cases i <;> fin_cases j <;> simp [grid] <;> omega
  have pa : ∃ m n : ℕ, Progression u |a| m n := by
    apply progression_of_squares
    · rw [← hu, show c-|a|-|b|+|a| = c+0*|a|+(-1)*|b| by ring]
      exact sample 0 (-1) (by omega) (by omega)
    · rw [← hu, show c-|a|-|b|+2*|a| = c+1*|a|+(-1)*|b| by ring]
      exact sample 1 (-1) (by omega) (by omega)
  have pb : ∃ m n : ℕ, Progression u |b| m n := by
    apply progression_of_squares
    · rw [← hu, show c-|a|-|b|+|b| = c+(-1)*|a|+0*|b| by ring]
      exact sample (-1) 0 (by omega) (by omega)
    · rw [← hu, show c-|a|-|b|+2*|b| = c+(-1)*|a|+1*|b| by ring]
      exact sample (-1) 1 (by omega) (by omega)
  have pab : ∃ m n : ℕ, Progression u (|a|+|b|) m n := by
    apply progression_of_squares
    · rw [← hu, show c-|a|-|b|+(|a|+|b|) = c+0*|a|+0*|b| by ring]
      exact sample 0 0 (by omega) (by omega)
    · rw [← hu, show c-|a|-|b|+2*(|a|+|b|) = c+1*|a|+1*|b| by ring]
      exact sample 1 1 (by omega) (by omega)
  obtain ⟨ma, na, pa⟩ := pa
  obtain ⟨mb, nb, pb⟩ := pb
  obtain ⟨mz, nz, pab⟩ := pab
  let x := min |a| |b|
  have hx : 0 < x := lt_min (abs_pos.mpr ha) (abs_pos.mpr hb)
  have hupper : 2*x < 3*(u : ℤ)^6 := by
    rcases le_total |a| |b| with h | h
    · simpa only [x, min_eq_left h] using
        (three_progression_norm hu0 (abs_pos.mpr ha) h pa pb pab).2.2.2.2.2.2
    · rw [add_comm] at pab
      simpa only [x, min_eq_right h] using
        (three_progression_norm hu0 (abs_pos.mpr hb) h pb pa pab).2.2.2.2.2.2
  have hlower : 3*(e : ℤ)^3 < x^2 := by
    apply opposite_step_bound he hx
    · rcases min_choice |a| |b| with h | h
      · rw [show x = |a| from h]
        simpa [c, sub_eq_add_neg] using sample (-1) 0 (by omega) (by omega)
      · rw [show x = |b| from h]
        simpa [c, sub_eq_add_neg] using sample 0 (-1) (by omega) (by omega)
    · rcases min_choice |a| |b| with h | h
      · rw [show x = |a| from h]
        simpa [c] using sample 1 0 (by omega) (by omega)
      · rw [show x = |b| from h]
        simpa [c] using sample 0 1 (by omega) (by omega)
  have hupp2 := pow_lt_pow_left₀ hupper (show 0 ≤ 2*x by positivity) (by decide : (2 : ℕ) ≠ 0)
  have hcubic : 4*(e : ℤ)^3 < 3*(u : ℤ)^12 := by nlinarith only [hupp2, hlower]
  have hheight : e < u^4 := by
    by_contra! h
    have h' : (u : ℤ)^4 ≤ (e : ℤ) := by exact_mod_cast h
    have hs := pow_le_pow_left₀ (show 0 ≤ (u : ℤ)^4 by positivity) h' 3
    nlinarith only [hcubic, hs, show 0 ≤ (e : ℤ)^3 by positivity]
  have huone : 1 < u := by
    by_contra! h
    have hz : u = 1 := by omega
    rw [hz] at hheight
    norm_num at hheight
    omega
  exact ⟨u, huone, hu, ⟨r, s, hrs.trans hu⟩, hmin, hupper, hlower, by exact_mod_cast hcubic, hheight⟩

#print axioms three_progression_norm
#print axioms opposite_step_bound
#print axioms grid_smallest_root_bound

end MagicSquareCenter.SmallestRootNorm
