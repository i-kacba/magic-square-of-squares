import MagicSquareResearch.AxisRankLatticeThree

/-! The planar lattice criterion in Proposition 3.4, with both congruences
on integral relations supplied as hypotheses. -/

namespace MagicSquareAxisRankLattice.Triangle

private abbrev V := ℤ × ℤ

open Lean Elab Term in
elab "latticeLemma%" mod:ident field:ident : term => do
  let name := mkPrivateNameCore (`MagicSquareResearch ++ mod.getId) (`MagicSquareAxisRankLattice ++ field.getId)
  unless (← getEnv).contains name do throwError "missing lattice lemma {name}"
  return mkConst name

private theorem sqNorm_nonneg {A B C L : ℝ} (hL : 0 < L)
    (minimum : ∀ z : V, z ≠ 0 → L ≤ sqNorm A B C z) (z : V) :
    0 ≤ sqNorm A B C z := by
  by_cases hz : z = 0
  · subst z
    norm_num [latticeLemma% AxisRankLatticeThreeBounds sqNorm_formula]
  · exact hL.le.trans (minimum z hz)

/-- The squared planar Hermite bound. A positive lower bound on squared
length suffices, even if a shortest vector has not been supplied. -/
theorem hermite_sq {A B C L : ℝ} (hL : 0 < L)
    (minimum : ∀ z : ℤ × ℤ, z ≠ 0 → L ≤ sqNorm A B C z) :
    3/4 * L^2 ≤ A*C - (B/2)^2 := by
  let Q := sqNorm A B C
  let S : Set ℝ := {r | ∃ z : V, z ≠ 0 ∧ Q z = r}
  have ne : S.Nonempty := ⟨_, (1, 0), by decide, rfl⟩
  have low : L ∈ lowerBounds S := by
    rintro _ ⟨z, hz, rfl⟩
    exact minimum z hz
  let l := sInf S
  have Ll : L ≤ l := le_csInf ne low
  have hl : 0 < l := hL.trans_le Ll
  have minl (z : V) (hz : z ≠ 0) : l ≤ Q z := csInf_le ⟨L, low⟩ ⟨z, hz, rfl⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, short⟩ := exists_lt_of_csInf_lt ne (show l < 3*l by linarith)
  obtain ⟨t, basis⟩ := (latticeLemma% AxisRankLatticeThreeBounds primitive_basis) hl minl hz short
  have disc := (latticeLemma% AxisRankLatticeThreeBounds disc_lower) hl minl hz short basis
  calc
    3/4 * L^2 ≤ 3/4 * l^2 := by
      gcongr
    _ ≤ A*C - (B/2)^2 := disc

private theorem affine_det_eq (u v w : V) :
    det v w + det w u + det u v = -det (u-v) (w-v) := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]
  ring

private theorem triangle_energy (A B C : ℝ) (u v w : V) :
    3 * sqNorm A B C (u-w) + sqNorm A B C (u+w-(2:ℤ) • v) +
      2 * sqNorm A B C (u+v+w) =
      6 * (sqNorm A B C u + sqNorm A B C v + sqNorm A B C w) := by
  simp only [latticeLemma% AxisRankLatticeThreeBounds sqNorm_formula,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
    Prod.smul_fst, Prod.smul_snd]
  simp only [zsmul_eq_mul]
  push_cast
  ring

private theorem affine_det_sq_lt {A B C L ρ : ℝ} (hL : 0 < L)
    (minimum : ∀ z : V, z ≠ 0 → L ≤ sqNorm A B C z)
    {u v w : V} (hu : sqNorm A B C u < ρ*L) (hv : sqNorm A B C v < ρ*L)
    (hw : sqNorm A B C w < ρ*L) :
    (det (u-v) (w-v) : ℝ)^2 < (3*ρ)^2 := by
  let Q := sqNorm A B C
  let x := u-w
  let y := u+w-(2:ℤ) • v
  let k := det (u-v) (w-v)
  let D := A*C - (B/2)^2
  have cross : det x y = 2*k := by
    simp only [x, y, k, det, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd]
    simp only [zsmul_eq_mul]
    ring
  have crossR : (det x y : ℝ) = 2*(k : ℝ) := by exact_mod_cast cross
  have energy : 3*Q x + Q y < 18*(ρ*L) := by
    linarith only [triangle_energy A B C u v w, hu, hv, hw, sqNorm_nonneg hL minimum (u+v+w)]
  have energy₀ : 0 ≤ 3*Q x + Q y := by
    linarith only [sqNorm_nonneg hL minimum x, sqNorm_nonneg hL minimum y]
  have upper : (3*Q x + Q y)^2 < (18*(ρ*L))^2 := by
    nlinarith only [mul_pos (sub_pos.mpr energy)
      (show 0 < 18*(ρ*L) + (3*Q x + Q y) by linarith only [energy, energy₀])]
  have gram := (latticeLemma% AxisRankLatticeThreeBounds gram_det) A B C x y
  rw [crossR] at gram
  change Q x * Q y - ((latticeLemma% AxisRankLatticeThreeBounds pairing) A B C x y)^2 =
    D * (2*(k : ℝ))^2 at gram
  have lower : 36*L^2*(k : ℝ)^2 ≤ (3*Q x + Q y)^2 := by
    calc
      _ ≤ 48*D*(k : ℝ)^2 := by
        have h := mul_le_mul_of_nonneg_right (hermite_sq hL minimum) (sq_nonneg (k : ℝ))
        change 3/4 * L^2 * (k : ℝ)^2 ≤ D * (k : ℝ)^2 at h
        linarith only [h]
      _ ≤ _ := by
        nlinarith only [gram, sq_nonneg ((latticeLemma% AxisRankLatticeThreeBounds pairing) A B C x y),
          sq_nonneg (3*Q x - Q y)]
  have scaled : L^2 * (k : ℝ)^2 < L^2 * (3*ρ)^2 := by nlinarith only [lower, upper]
  by_contra! h
  exact (not_le_of_gt scaled) (mul_le_mul_of_nonneg_left h (sq_nonneg L))

private theorem common_direction {x y : V} (hx : x ≠ 0) (hxy : det x y = 0) :
    ∃ (z : V) (i j : ℤ), z ≠ 0 ∧ x = i • z ∧ y = j • z := by
  let g : ℤ := Int.gcd x.1 x.2
  obtain ⟨a, ha⟩ := Int.gcd_dvd_left x.1 x.2
  obtain ⟨b, hb⟩ := Int.gcd_dvd_right x.1 x.2
  let z : V := (a,b)
  have fac : x = g • z := Prod.ext ha hb
  have g₀ : g ≠ 0 := by
    intro hg
    exact hx (by simp [fac, hg])
  have z₀ : z ≠ 0 := by
    intro hz
    exact hx (by simp [fac, hz])
  let t : V := (-Int.gcdB x.1 x.2, Int.gcdA x.1 x.2)
  have basis : det z t = 1 := by
    apply mul_left_cancel₀ g₀
    have bezout : g = x.1 * Int.gcdA x.1 x.2 + x.2 * Int.gcdB x.1 x.2 :=
      Int.gcd_eq_gcd_ab _ _
    change x.1 = g*a at ha
    change x.2 = g*b at hb
    dsimp [det, z, t]
    linear_combination -bezout - Int.gcdA x.1 x.2 * ha - Int.gcdB x.1 x.2 * hb
  have dep : g * det z y = 0 := by
    rw [fac] at hxy
    change (g*z.1)*y.2 - (g*z.2)*y.1 = 0 at hxy
    unfold det
    linear_combination hxy
  have coord := det_smul_eq z t y
  rw [basis, one_smul, (mul_eq_zero.mp dep).resolve_left g₀, zero_smul, add_zero] at coord
  exact ⟨z, g, det y t, z₀, fac, coord⟩

private theorem sq_le_of_dvd {m k : ℤ} (h : m ∣ k) (hk : k ≠ 0) :
    (m : ℝ)^2 ≤ (k : ℝ)^2 := by
  obtain ⟨r, rfl⟩ := h
  have hr : r ≠ 0 := fun h => hk (by simp [h])
  have one_le : (1 : ℝ)^2 ≤ (r : ℝ)^2 := by
    simpa only [Nat.cast_one] using (latticeLemma% AxisRankLatticeThreeBounds lower_sq_of_natAbs)
      (by omega : 1 ≤ r.natAbs)
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left one_le (sq_nonneg (m : ℝ))]

private theorem second_difference_bound {A B C L ρ : ℝ} (hL : 0 < L)
    (minimum : ∀ z : V, z ≠ 0 → L ≤ sqNorm A B C z)
    {u v w : V} (hu : sqNorm A B C u < ρ*L) (hv : sqNorm A B C v < ρ*L)
    (hw : sqNorm A B C w < ρ*L) :
    sqNorm A B C (u+w-(2:ℤ) • v) < 16*(ρ*L) := by
  let Q := sqNorm A B C
  have energy :
      Q (u+w-(2:ℤ) • v) + 2*Q (u+v) + 2*Q (v+w) + Q (u-w) =
        4*(Q u + 2*Q v + Q w) := by
    simp only [Q, latticeLemma% AxisRankLatticeThreeBounds sqNorm_formula,
      Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd]
    simp only [zsmul_eq_mul]
    push_cast
    ring
  linarith only [energy, hu, hv, hw, sqNorm_nonneg hL minimum (u+v),
    sqNorm_nonneg hL minimum (v+w), sqNorm_nonneg hL minimum (u-w)]

/-- The triangle criterion. The two moduli are independent; take the second
one to be `p^s` for Proposition 3.4. All norms in the hypotheses are squared. -/
theorem progression_of_short {A B C L ρ : ℝ} (hL : 0 < L)
    (minimum : ∀ z : ℤ × ℤ, z ≠ 0 → L ≤ sqNorm A B C z)
    {M P : ℤ} {u v w : ℤ × ℤ}
    (hu : sqNorm A B C u < ρ*L) (hv : sqNorm A B C v < ρ*L)
    (hw : sqNorm A B C w < ρ*L)
    (hsum : ∀ a b c : ℤ, a • u + b • v + c • w = 0 → M ∣ a+b+c)
    (hdiff : ∀ a b c : ℤ, a • u + b • v + c • w = 0 → a+b+c = 0 → P ∣ c-a)
    (hM : 3*ρ ≤ (M : ℝ)) (hP : 16*ρ ≤ (P : ℝ)^2) :
    u+w = (2:ℤ) • v := by
  have ρpos : 0 < ρ :=
    pos_of_mul_pos_left ((sqNorm_nonneg hL minimum u).trans_lt hu) hL.le
  have hline : det (u-v) (w-v) = 0 := by
    by_contra hk
    have div : M ∣ det (u-v) (w-v) := by
      apply dvd_neg.mp
      rw [← affine_det_eq]
      exact hsum _ _ _ ((latticeLemma% AxisRankLatticeThree signed_minors) u v w)
    exact (not_lt_of_ge ((pow_le_pow_left₀ (by positivity) hM 2).trans (sq_le_of_dvd div hk)))
      (affine_det_sq_lt hL minimum hu hv hw)
  have direction : ∃ (z : V) (i j : ℤ), z ≠ 0 ∧ u-v = i • z ∧ w-v = j • z := by
    by_cases h : u-v = 0
    · by_cases h' : w-v = 0
      · exact ⟨(1,0), 0, 0, by decide, by simpa using h, by simpa using h'⟩
      · exact ⟨w-v, 0, 1, h', by simpa using h, by simp⟩
    · exact common_direction h hline
  obtain ⟨z, i, j, hz, hi, hj⟩ := direction
  have rel : j • u + (i-j) • v + (-i) • w = 0 := by
    calc
      _ = j • (u-v) - i • (w-v) := by module
      _ = 0 := by rw [hi, hj, smul_smul, smul_smul, mul_comm j i, sub_self]
  have div : P ∣ i+j := by
    have h := hdiff _ _ _ rel (by ring)
    rw [show -i-j = -(i+j) by ring, dvd_neg] at h
    exact h
  have diff : u+w-(2:ℤ) • v = (i+j) • z := by
    calc
      _ = (u-v)+(w-v) := by module
      _ = _ := by rw [hi, hj, add_smul]
  have sum₀ : i+j = 0 := by
    by_contra hn
    have bound := second_difference_bound hL minimum hu hv hw
    rw [diff, latticeLemma% AxisRankLatticeThreeBounds sqNorm_smul] at bound
    have ge := mul_le_mul_of_nonneg_left (minimum z hz) (sq_nonneg ((i+j : ℤ) : ℝ))
    have large := mul_le_mul_of_nonneg_right (hP.trans (sq_le_of_dvd div hn)) hL.le
    linarith only [bound, ge, large]
  rw [sum₀, zero_smul] at diff
  exact sub_eq_zero.mp diff

/-- The prime-power form of the triangle criterion in Proposition 3.4. -/
theorem progression_of_prime_power {A B C L ρ : ℝ} (hL : 0 < L)
    (minimum : ∀ z : ℤ × ℤ, z ≠ 0 → L ≤ sqNorm A B C z)
    {M p : ℤ} {s : ℕ} {u v w : ℤ × ℤ}
    (hu : sqNorm A B C u < ρ*L) (hv : sqNorm A B C v < ρ*L)
    (hw : sqNorm A B C w < ρ*L)
    (hsum : ∀ a b c : ℤ, a • u + b • v + c • w = 0 → M ∣ a+b+c)
    (hdiff : ∀ a b c : ℤ, a • u + b • v + c • w = 0 → a+b+c = 0 → p^s ∣ c-a)
    (hM : 3*ρ ≤ (M : ℝ)) (hP : 16*ρ ≤ (p : ℝ)^(2*s)) :
    u+w = (2:ℤ) • v := by
  apply progression_of_short hL minimum hu hv hw hsum hdiff hM
  simpa only [Int.cast_pow, ← pow_mul, Nat.mul_comm s 2] using hP

#print axioms hermite_sq
#print axioms progression_of_short
#print axioms progression_of_prime_power

end MagicSquareAxisRankLattice.Triangle
