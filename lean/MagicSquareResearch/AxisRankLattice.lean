import Mathlib

/-! Short vectors in a two-dimensional lattice with a real quadratic form. -/

namespace MagicSquareAxisRankLattice

private def form (A B C x y : ℝ) : ℝ := A * x^2 + B * x*y + C * y^2

/-- The value of the quadratic form on integral coordinates. -/
def sqNorm (A B C : ℝ) (u : ℤ × ℤ) : ℝ := form A B C u.1 u.2

/-- The determinant of the two column vectors in integral coordinates. -/
def det (u v : ℤ × ℤ) : ℤ := u.1*v.2 - u.2*v.1

private theorem blend {L a b p : ℝ} (ha : L ≤ a) (hb : L ≤ b)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : L ≤ (1-p)*a + p*b := by
  have h := add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hp'))
    (mul_le_mul_of_nonneg_left hb hp)
  linarith

private theorem quarter {x q : ℝ} (hq : 0 ≤ q) :
    x*(1-x)*q ≤ q/4 := by
  have h : x*(1-x) ≤ 1/4 := by nlinarith only [sq_nonneg (x-1/2)]
  linarith only [mul_le_mul_of_nonneg_right h hq]

/-- An independent pair of vectors below twice the lattice minimum in squared
length generates the whole lattice. -/
theorem short_pair_spans {A B C L : ℝ} (hL : 0 < L)
    (minimum : ∀ p : ℤ × ℤ, p ≠ 0 → L ≤ sqNorm A B C p)
    {u v : ℤ × ℤ} (independent : det u v ≠ 0)
    (hu : sqNorm A B C u < 2*L) (hv : sqNorm A B C v < 2*L)
    (w : ℤ × ℤ) : ∃ m n : ℤ, w = m • u + n • v := by
  have hu₀ : u ≠ 0 := by rintro rfl; exact independent (by simp [det])
  have hv₀ : v ≠ 0 := by rintro rfl; exact independent (by simp [det])
  let d : ℝ := (u.1 : ℝ)*v.2 - (u.2 : ℝ)*v.1
  have hd : d ≠ 0 := by dsimp [d]; exact_mod_cast independent
  let x : ℝ := ((w.1 : ℝ)*v.2 - (w.2 : ℝ)*v.1)/d
  let y : ℝ := ((u.1 : ℝ)*w.2 - (u.2 : ℝ)*w.1)/d
  have wx : x*(u.1 : ℝ) + y*(v.1 : ℝ) = w.1 := by
    dsimp only [x,y]
    field_simp [hd]
    dsimp [d]
    ring
  have wy : x*(u.2 : ℝ) + y*(v.2 : ℝ) = w.2 := by
    dsimp only [x,y]
    field_simp [hd]
    dsimp [d]
    ring
  let m := ⌊x⌋
  let n := ⌊y⌋
  let s : ℝ := x-m
  let t : ℝ := y-n
  have hs₀ : 0 ≤ s := sub_nonneg.mpr (Int.floor_le x)
  have ht₀ : 0 ≤ t := sub_nonneg.mpr (Int.floor_le y)
  have hs₁ : s ≤ 1 := (Int.fract_lt_one x).le
  have ht₁ : t ≤ 1 := (Int.fract_lt_one y).le
  let f (p q : ℝ) : ℝ :=
    form A B C (p*(u.1 : ℝ) + q*(v.1 : ℝ)) (p*(u.2 : ℝ) + q*(v.2 : ℝ))
  have residual (i j : ℤ) :
      sqNorm A B C (w - ((m+i) • u + (n+j) • v)) = f (s-i) (t-j) := by
    change form A B C
      ((w.1 - ((m+i)*u.1 + (n+j)*v.1) : ℤ) : ℝ)
      ((w.2 - ((m+i)*u.2 + (n+j)*v.2) : ℤ) : ℝ) = _
    push_cast
    rw [← wx, ← wy]
    unfold f
    congr 1 <;> dsimp only [s,t] <;> ring
  by_contra hn
  push Not at hn
  have bound (i j : ℤ) : L ≤ f (s-i) (t-j) := by
    rw [← residual]
    exact minimum _ (sub_ne_zero.mpr (hn (m+i) (n+j)))
  have h00 : L ≤ f s t := by simpa using bound 0 0
  have h01 : L ≤ f s (t-1) := by simpa using bound 0 1
  have h10 : L ≤ f (s-1) t := by simpa using bound 1 0
  have h11 : L ≤ f (s-1) (t-1) := by simpa using bound 1 1
  have lower := blend (blend h00 h01 ht₀ ht₁) (blend h10 h11 ht₀ ht₁) hs₀ hs₁
  have average :
      (1-s)*((1-t)*f s t + t*f s (t-1)) + s*((1-t)*f (s-1) t + t*f (s-1) (t-1)) =
        s*(1-s)*sqNorm A B C u + t*(1-t)*sqNorm A B C v := by
    dsimp only [f, form, sqNorm]
    ring
  rw [average] at lower
  have qu := quarter (x := s) (hL.le.trans (minimum u hu₀))
  have qv := quarter (x := t) (hL.le.trans (minimum v hv₀))
  linarith

private theorem proportional {u v : ℤ × ℤ} (hu : u ≠ 0) (h : det u v = 0) :
    ∃ r : ℝ, (v.1 : ℝ) = r*(u.1 : ℝ) ∧ (v.2 : ℝ) = r*(u.2 : ℝ) := by
  have hd : (u.1 : ℝ)*v.2 - (u.2 : ℝ)*v.1 = 0 := by exact_mod_cast h
  by_cases hx : (u.1 : ℝ) = 0
  · have hy : (u.2 : ℝ) ≠ 0 := by
      intro hy
      apply hu
      exact Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)
    have hvx : (v.1 : ℝ) = 0 := by
      rw [hx, zero_mul, zero_sub] at hd
      exact (mul_eq_zero.mp (neg_eq_zero.mp hd)).resolve_left hy
    exact ⟨(v.2 : ℝ)/u.2, by rw [hx, hvx, mul_zero], (div_mul_cancel₀ _ hy).symm⟩
  · refine ⟨(v.1 : ℝ)/u.1, (div_mul_cancel₀ _ hx).symm, ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff hx]
    linear_combination hd

/-- Two nonzero short vectors different up to sign are independent. -/
theorem short_pair_independent {A B C L : ℝ} (hL : 0 < L)
    (minimum : ∀ p : ℤ × ℤ, p ≠ 0 → L ≤ sqNorm A B C p)
    {u v : ℤ × ℤ} (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) (hne : v ≠ u) (hne' : v ≠ -u)
    (hu : sqNorm A B C u < 2*L) (hv : sqNorm A B C v < 2*L) : det u v ≠ 0 := by
  intro dependent
  obtain ⟨r, hx, hy⟩ := proportional hu₀ dependent
  have residual (k : ℤ) : sqNorm A B C (v-k • u) = (r-k)^2*sqNorm A B C u := by
    change form A B C ((v.1 - k*u.1 : ℤ) : ℝ) ((v.2 - k*u.2 : ℤ) : ℝ) = _
    push_cast
    rw [hx, hy]
    unfold sqNorm form
    ring
  have member : ∃ k : ℤ, v = k • u := by
    by_contra hn
    push Not at hn
    let k := ⌊r⌋
    let s : ℝ := r-k
    have hs₀ : 0 ≤ s := sub_nonneg.mpr (Int.floor_le r)
    have hs₁ : s ≤ 1 := (Int.fract_lt_one r).le
    have H (j : ℤ) := minimum (v-j • u) (sub_ne_zero.mpr (hn j))
    have lower := blend (H k) (H (k+1)) hs₀ hs₁
    rw [residual, residual, show r - ((k+1 : ℤ) : ℝ) = s-1 by push_cast; dsimp [s]; ring]
      at lower
    change L ≤ (1-s)*(s^2*sqNorm A B C u) + s*((s-1)^2*sqNorm A B C u) at lower
    rw [show (1-s)*(s^2*sqNorm A B C u) + s*((s-1)^2*sqNorm A B C u) =
      s*(1-s)*sqNorm A B C u by ring] at lower
    linarith [quarter (x := s) (hL.le.trans (minimum u hu₀))]
  obtain ⟨k, rfl⟩ := member
  have hk₀ : k ≠ 0 := by rintro rfl; exact hv₀ (zero_smul _ _)
  have hk₁ : k ≠ 1 := by rintro rfl; exact hne (one_smul _ _)
  have hk₂ : k ≠ -1 := by rintro rfl; exact hne' (neg_one_zsmul _)
  have hk : (4 : ℝ) ≤ (k : ℝ)^2 := by
    rcases (show k ≤ -2 ∨ 2 ≤ k by omega) with h | h
    · have h' : (k : ℝ) ≤ -2 := by exact_mod_cast h
      nlinarith only [mul_nonneg (show 0 ≤ -(k : ℝ)-2 by linarith)
        (show 0 ≤ -(k : ℝ)+2 by linarith)]
    · have h' : (2 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith only [mul_nonneg (show 0 ≤ (k : ℝ)-2 by linarith)
        (show 0 ≤ (k : ℝ)+2 by linarith)]
  have norm_mul : sqNorm A B C (k • u) = (k : ℝ)^2 * sqNorm A B C u := by
    change form A B C ((k*u.1 : ℤ) : ℝ) ((k*u.2 : ℤ) : ℝ) = _
    push_cast
    unfold sqNorm form
    ring
  rw [norm_mul] at hv
  linarith [minimum u hu₀, mul_le_mul_of_nonneg_right hk (hL.le.trans (minimum u hu₀))]

private theorem det_combination (u v : ℤ × ℤ) (m n a b : ℤ) :
    det (m • u + n • v) (a • u + b • v) = (m*b - n*a)*det u v := by
  change (m*u.1+n*v.1)*(a*u.2+b*v.2) - (m*u.2+n*v.2)*(a*u.1+b*v.1) = _
  unfold det
  ring

private theorem det_isUnit {u v : ℤ × ℤ}
    (spans : ∀ w : ℤ × ℤ, ∃ m n : ℤ, w = m • u + n • v) : IsUnit (det u v) := by
  obtain ⟨m, n, hm⟩ := spans (1,0)
  obtain ⟨a, b, ha⟩ := spans (0,1)
  have h := det_combination u v m n a b
  rw [← hm, ← ha] at h
  have h' : (m*b-n*a)*det u v = 1 := h.symm
  exact isUnit_of_mul_isUnit_right (h' ▸ isUnit_one)

/-- Three nonzero short vectors that are pairwise distinct up to sign obey a
relation with coefficients in `{−1, 1}`. -/
theorem signed_relation_of_three_short {A B C L : ℝ} (hL : 0 < L)
    (minimum : ∀ p : ℤ × ℤ, p ≠ 0 → L ≤ sqNorm A B C p)
    {u v w : ℤ × ℤ} (hu₀ : u ≠ 0) (hv₀ : v ≠ 0) (hw₀ : w ≠ 0)
    (hu : sqNorm A B C u < 2*L) (hv : sqNorm A B C v < 2*L)
    (hw : sqNorm A B C w < 2*L)
    (hvu : v ≠ u) (hvu' : v ≠ -u) (hwu : w ≠ u) (hwu' : w ≠ -u)
    (hwv : w ≠ v) (hwv' : w ≠ -v) :
    ∃ m n : ℤ, (m = 1 ∨ m = -1) ∧ (n = 1 ∨ n = -1) ∧ w = m • u + n • v := by
  have uv := short_pair_spans hL minimum
    (short_pair_independent hL minimum hu₀ hv₀ hvu hvu' hu hv) hu hv
  have uw := det_isUnit (short_pair_spans hL minimum
    (short_pair_independent hL minimum hu₀ hw₀ hwu hwu' hu hw) hu hw)
  have vw := det_isUnit (short_pair_spans hL minimum
    (short_pair_independent hL minimum hv₀ hw₀ hwv hwv' hv hw) hv hw)
  obtain ⟨m, n, eq⟩ := uv w
  have dn : det u w = n*det u v := by
    rw [eq]
    simpa using det_combination u v 1 0 m n
  have dm : det v w = (-m)*det u v := by
    rw [eq]
    simpa using det_combination u v 0 1 m n
  rw [dn] at uw
  rw [dm] at vw
  have hm := Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left vw)
  have hn := Int.isUnit_iff.mp (isUnit_of_mul_isUnit_left uw)
  exact ⟨m, n, by rcases hm with h | h <;> omega, hn, eq⟩

#print axioms short_pair_spans
#print axioms short_pair_independent
#print axioms signed_relation_of_three_short

end MagicSquareAxisRankLattice
