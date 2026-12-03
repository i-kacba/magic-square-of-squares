import MagicSquareResearch.SupportTorus

/-! From the Laurent coefficient equations to a collision on a monomial curve. -/

namespace MagicSquareSupportTorus

/-- The coefficient of `t^m` in `c*t^n - c⁻¹*t^(-n)`. -/
def monomialCoeff {K : Type*} [Field K] (c : K) (n m : ℤ) : K :=
  (if n = m then c else 0) - (if -n = m then c⁻¹ else 0)

private theorem coeff_neg {K : Type*} [Field K] (c : K) (n : ℤ) {m : ℤ}
    (hm : 0 < m) : monomialCoeff c n (-m) = -(monomialCoeff c n m)⁻¹ := by
  by_cases h : n = m
  · have h' : m ≠ -m := by omega
    have h'' : -m ≠ m := by omega
    simp [monomialCoeff, h, h', h'']
  by_cases h' : n = -m
  · have h'' : m ≠ -m := by omega
    have h''' : -m ≠ m := by omega
    simp [monomialCoeff, h', h'', h''']
  have h'' : -n ≠ m := by omega
  have h''' : -n ≠ -m := by omega
  simp [monomialCoeff, h, h', h'', h''']

private theorem coeff_ne_zero_iff {K : Type*} [Field K] {c : K} (hc : c ≠ 0)
    {n m : ℤ} (hm : 0 < m) : monomialCoeff c n m ≠ 0 ↔ n = m ∨ n = -m := by
  by_cases h : n = m
  · have h' : -m ≠ m := by omega
    simp [monomialCoeff, h, h', hc]
  by_cases h' : n = -m
  · have h'' : -m ≠ m := by omega
    simp [monomialCoeff, h', h'', hc]
  have h'' : -n ≠ m := by omega
  simp [monomialCoeff, h, h', h'']

/-- The two layout equations for all Laurent coefficients force a constant
corner coordinate with zero projected offset on any nonconstant monomial curve. -/
theorem monomial_curve_collision {K : Type*} [Field K] [CharZero K]
    (c : Fin 4 → K) (n : Fin 4 → ℤ) (hc : ∀ i, c i ≠ 0) (hn : ∃ i, n i ≠ 0)
    (hs : ∀ m, monomialCoeff (c 0) (n 0) m + monomialCoeff (c 1) (n 1) m = monomialCoeff (c 2) (n 2) m)
    (hd : ∀ m, monomialCoeff (c 0) (n 0) m - monomialCoeff (c 1) (n 1) m = monomialCoeff (c 3) (n 3) m) :
    (n 0 = 0 ∧ c 0 - (c 0)⁻¹ = 0) ∨ (n 1 = 0 ∧ c 1 - (c 1)⁻¹ = 0) := by
  let F (i : Fin 4) (m : ℤ) := monomialCoeff (c i) (n i) m
  have classify (m : ℤ) (hm : 0 < m) :
      (F 0 m = 0 ∧ F 2 m = F 1 m ∧ F 3 m = -(F 1 m)) ∨
      (F 1 m = 0 ∧ F 2 m = F 0 m ∧ F 3 m = F 0 m) := by
    have hsm := hs (-m)
    have hdm := hd (-m)
    simp only [coeff_neg _ _ hm] at hsm hdm
    apply frequency_coefficients (hs m) (hd m)
    · linear_combination -hsm
    · linear_combination -hdm
  have find_freq (i : Fin 4) (hi : n i ≠ 0) : ∃ m : ℤ, 0 < m ∧ F i m ≠ 0 := by
    by_cases h : 0 < n i
    · exact ⟨n i, h, (coeff_ne_zero_iff (hc i) h).mpr (Or.inl rfl)⟩
    · have h' : 0 < -(n i) := by omega
      exact ⟨-(n i), h', (coeff_ne_zero_iff (hc i) h').mpr (Or.inr (by omega))⟩
  have edge_active {m : ℤ} (hm : 0 < m) (h : ∃ i, F i m ≠ 0) : F 2 m ≠ 0 := by
    obtain ⟨i, hi⟩ := h
    intro hz
    rcases classify m hm with ⟨h0,h2,h3⟩ | ⟨h1,h2,h3⟩
    · have h1 : F 1 m = 0 := h2.symm.trans hz
      fin_cases i <;> simp_all
    · have h0 : F 0 m = 0 := h2.symm.trans hz
      fin_cases i <;> simp_all
  obtain ⟨i, hi⟩ := hn
  obtain ⟨m, hm, him⟩ := find_freq i hi
  have edge_m := edge_active hm ⟨i, him⟩
  have omitted (j : Fin 4) (hj : F j m = 0) : n j = 0 := by
    by_contra h
    obtain ⟨k, hk, hjk⟩ := find_freq j h
    have edge_k := edge_active hk ⟨j, hjk⟩
    have nm := (coeff_ne_zero_iff (hc 2) hm).mp edge_m
    have nk := (coeff_ne_zero_iff (hc 2) hk).mp edge_k
    have eq : k = m := by omega
    exact hjk (eq ▸ hj)
  have const_zero (j : Fin 4) (hj : F j m ≠ 0) : F j 0 = 0 := by
    have h := (coeff_ne_zero_iff (hc j) hm).mp hj
    have h' : n j ≠ 0 := by omega
    have h'' : -n j ≠ 0 := by omega
    simp [F, monomialCoeff, h', h'']
  have hs0 : F 0 0 + F 1 0 = F 2 0 := hs 0
  have h2 := const_zero 2 edge_m
  rcases classify m hm with ⟨h0, h1, _⟩ | ⟨h1, h0, _⟩
  · have n0 := omitted 0 h0
    have h1' := const_zero 1 (h1.symm ▸ edge_m)
    have hzero : F 0 0 = 0 := by simpa [h1', h2] using hs0
    exact Or.inl ⟨n0, by simpa [F, monomialCoeff, n0] using hzero⟩
  · have n1 := omitted 1 h1
    have h0' := const_zero 0 (h0.symm ▸ edge_m)
    have hzero : F 1 0 = 0 := by simpa [h0', h2] using hs0
    exact Or.inr ⟨n1, by simpa [F, monomialCoeff, n1] using hzero⟩

private theorem max_abs_corner (a b : ℚ) : max |a + b| |a - b| = |a| + |b| := by
  apply le_antisymm
  · exact max_le (abs_add_le a b) (by simpa [sub_eq_add_neg] using abs_add_le a (-b))
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · calc
      _ = |a + b| := by rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by linarith)]
      _ ≤ _ := le_max_left _ _
  · calc
      _ = |a - b| := by
        rw [abs_of_nonneg ha, abs_of_nonpos hb, abs_of_nonneg (by linarith)]
        ring
      _ ≤ _ := le_max_right _ _
  · calc
      _ = |a - b| := by
        rw [abs_of_nonpos ha, abs_of_nonneg hb, abs_of_nonpos (by linarith)]
        ring
      _ ≤ _ := le_max_right _ _
  · calc
      _ = |a + b| := by
        rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (by linarith)]
        ring
      _ ≤ _ := le_max_left _ _

/-- A linear form with both coefficients nonzero reaches its maximum
absolute value in one of the two opposite corner pairs, and the two pairs
have different values. -/
theorem rectangle_corner_max {a b x y : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hxy : |x| < 1 ∨ |y| < 1) :
    |a*x + b*y| < max |a+b| |a-b| ∧ |a+b| ≠ |a-b| := by
  constructor
  · rw [max_abs_corner]
    calc
      _ ≤ |a*x| + |b*y| := abs_add_le _ _
      _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
      _ < |a| + |b| := by
        rcases hxy with hx' | hy'
        · have hs := mul_lt_mul_of_pos_left hx' (abs_pos.mpr ha)
          have hw := mul_le_mul_of_nonneg_left hy (abs_nonneg b)
          linarith
        · have hw := mul_le_mul_of_nonneg_left hx (abs_nonneg a)
          have hs := mul_lt_mul_of_pos_left hy' (abs_pos.mpr hb)
          linarith
  · intro h
    have hsq : |a + b| ^ 2 = |a - b| ^ 2 := congrArg (fun t : ℚ => t^2) h
    rw [sq_abs, sq_abs] at hsq
    have hz : a*b = 0 := by nlinarith
    exact (mul_ne_zero ha hb) hz

#print axioms rectangle_corner_max
#print axioms monomial_curve_collision

end MagicSquareSupportTorus
