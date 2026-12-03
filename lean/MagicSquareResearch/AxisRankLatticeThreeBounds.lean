import MagicSquareResearch.AxisRankLattice

/-! Determinant bounds for a pair of lattice vectors below the (3L) threshold. -/

namespace MagicSquareAxisRankLattice

private theorem sqNorm_formula (A B C : ℝ) (u : ℤ × ℤ) :
    sqNorm A B C u = A*(u.1 : ℝ)^2 + B*(u.1 : ℝ)*(u.2 : ℝ) + C*(u.2 : ℝ)^2 :=
  rfl

private theorem sqNorm_smul (A B C : ℝ) (k : ℤ) (u : ℤ × ℤ) :
    sqNorm A B C (k • u) = (k : ℝ)^2*sqNorm A B C u := by
  rw [sqNorm_formula, sqNorm_formula]
  change A*((k*u.1 : ℤ) : ℝ)^2 + B*((k*u.1 : ℤ) : ℝ)*((k*u.2 : ℤ) : ℝ) +
    C*((k*u.2 : ℤ) : ℝ)^2 = _
  push_cast
  ring

private theorem sqNorm_neg (A B C : ℝ) (u : ℤ × ℤ) :
    sqNorm A B C (-u) = sqNorm A B C u := by
  simpa using sqNorm_smul A B C (-1) u

private theorem lower_sq_of_natAbs {k : ℤ} {n : ℕ} (h : n ≤ k.natAbs) :
    (n : ℝ)^2 ≤ (k : ℝ)^2 := by
  have abs_eq : (k.natAbs : ℝ) = |(k : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have le_abs : (n : ℝ) ≤ |(k : ℝ)| := by rw [← abs_eq]; exact_mod_cast h
  rw [← sq_abs (k : ℝ)]
  exact pow_le_pow_left₀ (by positivity) le_abs 2

/-- Every nonzero vector below the (3L) threshold is primitive. -/
theorem short_not_multiple {A B C L : ℝ} (hL : 0 < L)
    (minimum : ∀ p : ℤ × ℤ, p ≠ 0 → L ≤ sqNorm A B C p)
    {u : ℤ × ℤ} (u0 : u ≠ 0) (short : sqNorm A B C u < 3*L)
    {k : ℤ} (hk : 2 ≤ k.natAbs) : ¬ ∃ v : ℤ × ℤ, u = k • v := by
  rintro ⟨v, rfl⟩
  have v0 : v ≠ 0 := by rintro rfl; exact u0 (smul_zero _)
  have lo := minimum v v0
  have lo_sq := lower_sq_of_natAbs hk
  norm_num at lo_sq
  rw [sqNorm_smul] at short
  linarith only [short, lo, hL, mul_le_mul_of_nonneg_right lo_sq (hL.le.trans lo)]

private theorem primitive_basis {A B C L : ℝ} (hL : 0 < L)
    (minimum : ∀ p : ℤ × ℤ, p ≠ 0 → L ≤ sqNorm A B C p)
    {u : ℤ × ℤ} (u0 : u ≠ 0) (short : sqNorm A B C u < 3*L) :
    ∃ v : ℤ × ℤ, det u v = 1 := by
  let g := Int.gcd u.1 u.2
  obtain ⟨x, hx⟩ := Int.gcd_dvd_left u.1 u.2
  obtain ⟨y, hy⟩ := Int.gcd_dvd_right u.1 u.2
  have fac : u = (g : ℤ) • (x,y) := Prod.ext hx hy
  have g0 : g ≠ 0 := by
    intro hg
    exact u0 (by simpa [hg] using fac)
  have g1 : g = 1 := by
    by_contra h
    have hg : 2 ≤ (g : ℤ).natAbs := by simpa using (show 2 ≤ g by omega)
    exact short_not_multiple hL minimum u0 short hg ⟨_, fac⟩
  refine ⟨(-Int.gcdB u.1 u.2, Int.gcdA u.1 u.2), ?_⟩
  have bezout : (g : ℤ) = u.1*Int.gcdA u.1 u.2 + u.2*Int.gcdB u.1 u.2 :=
    Int.gcd_eq_gcd_ab _ _
  rw [g1] at bezout
  unfold det
  dsimp
  linear_combination -bezout

private noncomputable def pairing (A B C : ℝ) (u v : ℤ × ℤ) : ℝ :=
  A*(u.1 : ℝ)*(v.1 : ℝ) + B/2*((u.1 : ℝ)*(v.2 : ℝ)+(u.2 : ℝ)*(v.1 : ℝ)) +
    C*(u.2 : ℝ)*(v.2 : ℝ)

private theorem pairing_shift (A B C : ℝ) (u v : ℤ × ℤ) (m : ℤ) :
    pairing A B C u (m • u+v) = (m : ℝ)*sqNorm A B C u + pairing A B C u v := by
  rw [sqNorm_formula]
  unfold pairing
  change A*(u.1 : ℝ)*((m*u.1+v.1 : ℤ) : ℝ) +
    B/2*((u.1 : ℝ)*((m*u.2+v.2 : ℤ) : ℝ)+(u.2 : ℝ)*((m*u.1+v.1 : ℤ) : ℝ)) +
    C*(u.2 : ℝ)*((m*u.2+v.2 : ℤ) : ℝ) = _
  push_cast
  ring

private theorem gram_det (A B C : ℝ) (u v : ℤ × ℤ) :
    sqNorm A B C u*sqNorm A B C v - (pairing A B C u v)^2 =
      (A*C-(B/2)^2)*(det u v : ℝ)^2 := by
  simp only [sqNorm_formula, pairing, det]
  push_cast
  ring

private theorem det_self (u : ℤ × ℤ) : det u u = 0 := by
  simp [det, mul_comm]

private theorem det_add_right (u v w : ℤ × ℤ) : det u (v+w) = det u v+det u w := by
  change u.1*(v.2+w.2)-u.2*(v.1+w.1) = _
  unfold det
  ring

private theorem det_smul_right (u v : ℤ × ℤ) (m : ℤ) : det u (m • v) = m*det u v := by
  change u.1*(m*v.2)-u.2*(m*v.1) = _
  unfold det
  ring

private theorem det_neg_right (u v : ℤ × ℤ) : det u (-v) = -det u v := by
  simpa using det_smul_right u v (-1)

private theorem disc_lower {A B C L : ℝ} (hL : 0 < L)
    (minimum : ∀ p : ℤ × ℤ, p ≠ 0 → L ≤ sqNorm A B C p)
    {u : ℤ × ℤ} (u0 : u ≠ 0) (short : sqNorm A B C u < 3*L)
    {v : ℤ × ℤ} (basis : det u v = 1) : 3/4*L^2 ≤ A*C-(B/2)^2 := by
  have qmin := minimum u u0
  have qpos := hL.trans_le qmin
  let t := pairing A B C u v / sqNorm A B C u
  let m := -⌊t+1/2⌋
  let w := m • u + v
  have d : det u w = 1 := by
    dsimp only [w]
    rw [det_add_right, det_smul_right, det_self, mul_zero, zero_add, basis]
  have w0 : w ≠ 0 := by intro e; rw [e] at d; simp [det] at d
  have interval : -(1/2 : ℝ) ≤ t+(m : ℝ) ∧ t+(m : ℝ) ≤ 1/2 := by
    have lo := Int.floor_le (t+1/2)
    have hi := Int.lt_floor_add_one (t+1/2)
    dsimp [m]
    push_cast
    constructor <;> linarith
  have shift : pairing A B C u w = (t+(m : ℝ))*sqNorm A B C u := by
    dsimp only [w]
    rw [pairing_shift, add_mul, show t*sqNorm A B C u = pairing A B C u v from
      div_mul_cancel₀ _ qpos.ne']
    ring
  have low := mul_le_mul_of_nonneg_right interval.1 qpos.le
  have high := mul_le_mul_of_nonneg_right interval.2 qpos.le
  rw [← shift] at low high
  have pairing_sq : (pairing A B C u w)^2 ≤ (sqNorm A B C u)^2/4 := by
    nlinarith only [mul_nonneg
      (show 0 ≤ sqNorm A B C u/2 - pairing A B C u w by linarith)
      (show 0 ≤ sqNorm A B C u/2 + pairing A B C u w by linarith)]
  have gram := gram_det A B C u w
  rw [d] at gram
  norm_num at gram
  have prod := mul_le_mul_of_nonneg_left (minimum w w0) qpos.le
  have bracket := mul_nonneg (sub_nonneg.mpr qmin) (sub_nonneg.mpr short.le)
  nlinarith only [gram, prod, bracket, pairing_sq]

private theorem no_index_three_sum {A B C L : ℝ}
    (minimum : ∀ p : ℤ × ℤ, p ≠ 0 → L ≤ sqNorm A B C p)
    {u v w : ℤ × ℤ} (independent : det u v ≠ 0)
    (hu : sqNorm A B C u < 3*L) (hv : sqNorm A B C v < 3*L) :
    u+v ≠ (3 : ℤ) • w := by
  intro eq
  have d : det u v = 3*det u w := by
    simpa only [det_add_right, det_smul_right, det_self, zero_add] using congrArg (det u) eq
  have w0 : w ≠ 0 := by
    intro h
    exact independent (by simpa [h, det] using d)
  have wu : w-u ≠ 0 := by
    intro h
    exact independent (by simpa [sub_eq_zero.mp h, det_self] using d)
  have wv : w-v ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h] at d
    exact independent (by omega)
  have value : 4*sqNorm A B C w + sqNorm A B C (w-u) + sqNorm A B C (w-v) =
      sqNorm A B C u + sqNorm A B C v := by
    have hv' : v = (3 : ℤ) • w-u := by rw [← eq]; abel
    rw [hv']
    simp only [sqNorm_formula, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      Int.zsmul_eq_mul]
    push_cast
    ring
  linarith only [value, hu, hv, minimum w w0, minimum (w-u) wu, minimum (w-v) wv]

/-- Integral Cramer's rule, also valid when the determinant vanishes. -/
theorem det_smul_eq (u v w : ℤ × ℤ) :
    det u v • w = det w v • u + det u w • v := by
  apply Prod.ext
  · change det u v*w.1 = det w v*u.1 + det u w*v.1
    unfold det
    ring
  · change det u v*w.2 = det w v*u.2 + det u w*v.2
    unfold det
    ring

/-- Distinct nonzero short vectors up to sign cannot be on the same line. -/
theorem short_pair_independent_below_three {A B C L : ℝ} (hL : 0 < L)
    (minimum : ∀ p : ℤ × ℤ, p ≠ 0 → L ≤ sqNorm A B C p)
    {u v : ℤ × ℤ} (u0 : u ≠ 0) (v0 : v ≠ 0) (different : v ≠ u) (sign : v ≠ -u)
    (hu : sqNorm A B C u < 3*L) (hv : sqNorm A B C v < 3*L) : det u v ≠ 0 := by
  intro dependent
  obtain ⟨w, hw⟩ := primitive_basis hL minimum u0 hu
  have coords : v = det v w • u := by
    simpa only [hw, dependent, one_smul, zero_smul, add_zero] using det_smul_eq u w v
  have large : 2 ≤ (det v w).natAbs := by
    by_contra! h
    rcases (show det v w = 0 ∨ det v w = 1 ∨ det v w = -1 by omega) with z | p | n
    · exact v0 (by simpa [z] using coords)
    · exact different (by simpa [p] using coords)
    · exact sign (by simpa [n] using coords)
  exact short_not_multiple hL minimum v0 hv large ⟨u, coords⟩

/-- The absolute determinant of a short independent pair is at most two. -/
theorem det_natAbs_le_two {A B C L : ℝ} (hL : 0 < L)
    (minimum : ∀ p : ℤ × ℤ, p ≠ 0 → L ≤ sqNorm A B C p)
    {u v : ℤ × ℤ} (independent : det u v ≠ 0)
    (hu : sqNorm A B C u < 3*L) (hv : sqNorm A B C v < 3*L) :
    (det u v).natAbs ≤ 2 := by
  have u0 : u ≠ 0 := by rintro rfl; exact independent (by simp [det])
  have v0 : v ≠ 0 := by rintro rfl; exact independent (by simp [det])
  obtain ⟨w, hw⟩ := primitive_basis hL minimum u0 hu
  have max3 : (det u v).natAbs ≤ 3 := by
    by_contra! h
    have sq := lower_sq_of_natAbs (show 4 ≤ (det u v).natAbs by omega)
    norm_num at sq
    have dlow := mul_le_mul_of_nonneg_right (disc_lower hL minimum u0 hu hw)
      (sq_nonneg (det u v : ℝ))
    have low := mul_le_mul_of_nonneg_left sq (by positivity : 0 ≤ 3/4*L^2)
    have high := (mul_lt_mul_of_pos_right hu (hL.trans_le (minimum v v0))).trans
      (mul_lt_mul_of_pos_left hv (by positivity : 0 < 3*L))
    nlinarith only [dlow, low, high, gram_det A B C u v, sq_nonneg (pairing A B C u v),
      sq_pos_of_pos hL]
  by_contra! h
  have abs3 : (det u v).natAbs = 3 := by omega
  have div3 : (3 : ℤ) ∣ det u v := by
    rcases (show det u v = 3 ∨ det u v = -3 by omega) with hp | hm
    · simp [hp]
    · simp [hm]
  obtain ⟨b, hb⟩ := div3
  let a := det v w
  have coords : v = a • u + det u v • w := by
    simpa only [hw, one_smul] using det_smul_eq u w v
  have lift (r s : ℤ) (hr : (3 : ℤ) ∣ r+s*a) :
      ∃ z : ℤ × ℤ, r • u+s • v = (3 : ℤ) • z := by
    obtain ⟨x, hx⟩ := hr
    refine ⟨x • u+(s*b) • w, ?_⟩
    calc
      r • u+s • v = (r+s*a) • u + (s*det u v) • w := by
        conv_lhs => rw [coords]
        module
      _ = _ := by rw [hx, hb]; module
  rcases (show (3 : ℤ) ∣ a ∨ (3 : ℤ) ∣ 1+a ∨ (3 : ℤ) ∣ 1-a by omega) with d | d | d
  · obtain ⟨z, hz⟩ := lift 0 1 (by simpa using d)
    exact short_not_multiple hL minimum v0 hv (k := 3) (by decide)
      ⟨z, by simpa using hz⟩
  · obtain ⟨z, hz⟩ := lift 1 1 (by simpa using d)
    exact no_index_three_sum minimum independent hu hv (by simpa using hz)
  · obtain ⟨z, hz⟩ := lift 1 (-1) (by simpa [sub_eq_add_neg] using d)
    have ind : det u (-v) ≠ 0 := by rwa [det_neg_right, neg_ne_zero]
    have short : sqNorm A B C (-v) < 3*L := by rwa [sqNorm_neg]
    exact no_index_three_sum minimum ind hu short (by simpa using hz)

#print axioms short_not_multiple
#print axioms short_pair_independent_below_three
#print axioms det_natAbs_le_two

end MagicSquareAxisRankLattice
