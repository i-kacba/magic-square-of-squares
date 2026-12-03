import MagicSquareResearch.AxisRankLatticeThreeBounds

/-! Signed coefficient types for three lattice vectors below the (3L) threshold. -/

namespace MagicSquareAxisRankLattice

/-- The absolute coefficients are all one, or exactly one coefficient is two. -/
def ThreeCoefficientType (a b c : ℤ) : Prop :=
  (a.natAbs, b.natAbs, c.natAbs) = (1,1,1) ∨
  (a.natAbs, b.natAbs, c.natAbs) = (2,1,1) ∨
  (a.natAbs, b.natAbs, c.natAbs) = (1,2,1) ∨
  (a.natAbs, b.natAbs, c.natAbs) = (1,1,2)

private theorem half_of_abs_two {a : ℤ} (ha : a.natAbs = 2) :
    ∃ b : ℤ, b.natAbs = 1 ∧ a = 2*b := by
  rcases (show a = 2 ∨ a = -2 by omega) with rfl | rfl
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨-1, by decide, by decide⟩

private theorem no_one_two_two {A B C L : ℝ} (hL : 0 < L)
    (minimum : ∀ p : ℤ × ℤ, p ≠ 0 → L ≤ sqNorm A B C p)
    {u v w : ℤ × ℤ} (u0 : u ≠ 0) (short : sqNorm A B C u < 3*L)
    {a b c : ℤ} (ha : a.natAbs = 1) (hb : b.natAbs = 2) (hc : c.natAbs = 2)
    (rel : a • u + b • v + c • w = 0) : False := by
  obtain ⟨r, _, hr⟩ := half_of_abs_two hb
  obtain ⟨s, _, hs⟩ := half_of_abs_two hc
  have fac : a • u = (2 : ℤ) • (-(r • v+s • w)) := by
    calc
      a • u = a • u - (a • u+b • v+c • w) := by rw [rel, sub_zero]
      _ = _ := by rw [hr, hs]; module
  exact short_not_multiple hL minimum u0 short (k := 2) (by decide)
    (by
      rcases (show a = 1 ∨ a = -1 by omega) with rfl | rfl
      · exact ⟨_, by simpa only [one_smul] using fac⟩
      · refine ⟨r • v+s • w, ?_⟩
        have h := congrArg (fun z : ℤ × ℤ => -z) fac
        simpa only [neg_one_zsmul, smul_neg, neg_neg] using h)

private theorem signed_minors (u v w : ℤ × ℤ) :
    det v w • u + det w u • v + det u v • w = 0 := by
  apply Prod.ext
  · change det v w*u.1 + det w u*v.1 + det u v*w.1 = 0
    unfold det
    ring
  · change det v w*u.2 + det w u*v.2 + det u v*w.2 = 0
    unfold det
    ring

/-- Three pairwise independent vectors below the (3L) threshold admit a
relation of absolute coefficient type ((1,1,1)) or ((2,1,1)) in some order. -/
theorem signed_relation_of_three_below_three {A B C L : ℝ} (hL : 0 < L)
    (minimum : ∀ p : ℤ × ℤ, p ≠ 0 → L ≤ sqNorm A B C p)
    {u v w : ℤ × ℤ} (uv : det u v ≠ 0) (vw : det v w ≠ 0) (wu : det w u ≠ 0)
    (hu : sqNorm A B C u < 3*L) (hv : sqNorm A B C v < 3*L)
    (hw : sqNorm A B C w < 3*L) :
    ∃ a b c : ℤ, ThreeCoefficientType a b c ∧ a • u + b • v + c • w = 0 := by
  let a := det v w
  let b := det w u
  let c := det u v
  have rel : a • u+b • v+c • w = 0 := signed_minors u v w
  have u0 : u ≠ 0 := by rintro rfl; exact uv (by simp [det])
  have v0 : v ≠ 0 := by rintro rfl; exact vw (by simp [det])
  have w0 : w ≠ 0 := by rintro rfl; exact wu (by simp [det])
  have abs_cases {n : ℤ} (hz : n ≠ 0) (hn : n.natAbs ≤ 2) :
      n.natAbs = 1 ∨ n.natAbs = 2 := by omega
  have ha := abs_cases vw (det_natAbs_le_two hL minimum vw hv hw)
  have hb := abs_cases wu (det_natAbs_le_two hL minimum wu hw hu)
  have hc := abs_cases uv (det_natAbs_le_two hL minimum uv hu hv)
  change a.natAbs = 1 ∨ a.natAbs = 2 at ha
  change b.natAbs = 1 ∨ b.natAbs = 2 at hb
  change c.natAbs = 1 ∨ c.natAbs = 2 at hc
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc
  · exact ⟨a, b, c, by simp [ThreeCoefficientType, ha, hb, hc], rel⟩
  · exact ⟨a, b, c, by simp [ThreeCoefficientType, ha, hb, hc], rel⟩
  · exact ⟨a, b, c, by simp [ThreeCoefficientType, ha, hb, hc], rel⟩
  · exact (no_one_two_two hL minimum u0 hu ha hb hc rel).elim
  · exact ⟨a, b, c, by simp [ThreeCoefficientType, ha, hb, hc], rel⟩
  · have rotated : b • v+c • w+a • u = 0 := by
      simpa only [add_assoc, add_comm, add_left_comm] using rel
    exact (no_one_two_two hL minimum v0 hv hb hc ha rotated).elim
  · have rotated : c • w+a • u+b • v = 0 := by
      simpa only [add_assoc, add_comm, add_left_comm] using rel
    exact (no_one_two_two hL minimum w0 hw hc ha hb rotated).elim
  · obtain ⟨r, hr, er⟩ := half_of_abs_two ha
    obtain ⟨s, hs, es⟩ := half_of_abs_two hb
    obtain ⟨t, ht, et⟩ := half_of_abs_two hc
    have scaled : (2 : ℤ) • (r • u+s • v+t • w) = 0 := by
      calc
        _ = (2*r) • u+(2*s) • v+(2*t) • w := by module
        _ = 0 := by rw [← er, ← es, ← et, rel]
    exact ⟨r, s, t, by simp [ThreeCoefficientType, hr, hs, ht],
      (smul_eq_zero_iff_right (by decide : (2 : ℤ) ≠ 0)).mp scaled⟩

/-- The same coefficient bound for three nonzero short vectors distinct up to sign. -/
theorem signed_relation_of_three_distinct_below_three {A B C L : ℝ} (hL : 0 < L)
    (minimum : ∀ p : ℤ × ℤ, p ≠ 0 → L ≤ sqNorm A B C p)
    {u v w : ℤ × ℤ} (u0 : u ≠ 0) (v0 : v ≠ 0) (w0 : w ≠ 0)
    (hvu : v ≠ u) (hvu' : v ≠ -u) (hwu : w ≠ u) (hwu' : w ≠ -u)
    (hwv : w ≠ v) (hwv' : w ≠ -v)
    (hu : sqNorm A B C u < 3*L) (hv : sqNorm A B C v < 3*L)
    (hw : sqNorm A B C w < 3*L) :
    ∃ a b c : ℤ, ThreeCoefficientType a b c ∧ a • u + b • v + c • w = 0 := by
  have uv := short_pair_independent_below_three hL minimum u0 v0 hvu hvu' hu hv
  have vw := short_pair_independent_below_three hL minimum v0 w0 hwv hwv' hv hw
  have uw := short_pair_independent_below_three hL minimum u0 w0 hwu hwu' hu hw
  have wu : det w u ≠ 0 := by
    rw [show det w u = -det u w by unfold det; ring]
    exact neg_ne_zero.mpr uw
  exact signed_relation_of_three_below_three hL minimum uv vw wu hu hv hw

#print axioms signed_relation_of_three_below_three
#print axioms signed_relation_of_three_distinct_below_three

end MagicSquareAxisRankLattice
