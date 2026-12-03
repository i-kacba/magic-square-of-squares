import MagicSquareResearch.Rotation
import Mathlib.Data.Rat.Sqrt

/-! A common rational square-unit rotation can be reconstructed from the
error vector of a signed relation between three unit-circle points. -/

namespace MagicSquares.Witness.Rotation

open MagicSquareCenter.Rotation

def gaussianMul (u v : Point) : Point :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1)

def SquarePhase (z : Point) : Prop :=
  ∃ w : Point, normSq w = 1 ∧ gaussianMul w w = z

theorem normSq_gaussianMul (u v : Point) :
    normSq (gaussianMul u v) = normSq u * normSq v := by
  dsimp [normSq, gaussianMul]
  ring

theorem imag_is_projection (v z : Point) :
    (gaussianMul v z).2 = project (v.2, v.1) z := by
  dsimp [gaussianMul, project]
  ring

private theorem square_phase_norm {z : Point} (h : SquarePhase z) : normSq z = 1 := by
  obtain ⟨u, hu, rfl⟩ := h
  rw [normSq_gaussianMul, hu]
  norm_num

theorem square_phase_mul {v z : Point} (hv : SquarePhase v) (hz : SquarePhase z) :
    SquarePhase (gaussianMul v z) := by
  obtain ⟨u, hu, rfl⟩ := hv
  obtain ⟨w, hw, rfl⟩ := hz
  refine ⟨gaussianMul u w, by rw [normSq_gaussianMul, hu, hw, mul_one], ?_⟩
  apply Prod.ext <;> dsimp [gaussianMul] <;> ring

theorem square_phase_imag_pairs (d : ℚ) :
    (∃ z, SquarePhase z ∧ z.2 = d) ↔ IsSquare (1 - d) ∧ IsSquare (1 + d) := by
  constructor
  · rintro ⟨_, ⟨w, hu, rfl⟩, rfl⟩
    change w.1^2 + w.2^2 = 1 at hu
    exact ⟨⟨w.1-w.2, by dsimp [gaussianMul]; nlinarith only [hu]⟩,
      ⟨w.1+w.2, by dsimp [gaussianMul]; nlinarith only [hu]⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    let w : Point := ((s+r)/2, (s-r)/2)
    refine ⟨gaussianMul w w, ⟨w, ?_, rfl⟩, ?_⟩
    · dsimp [w, normSq]
      nlinarith only [hr, hs]
    · dsimp [w, gaussianMul]
      nlinarith only [hr, hs]

private theorem square_phase_halves {z : Point} (h : SquarePhase z) :
    IsSquare ((1 + z.1) / 2) ∧ IsSquare ((1 - z.1) / 2) := by
  obtain ⟨w, hw, rfl⟩ := h
  change w.1^2 + w.2^2 = 1 at hw
  exact ⟨⟨w.1, by dsimp [gaussianMul]; nlinarith only [hw]⟩,
    ⟨w.2, by dsimp [gaussianMul]; nlinarith only [hw]⟩⟩

theorem square_phase_iff_half_real {z : Point} (hz : normSq z = 1) :
    SquarePhase z ↔ IsSquare ((1 + z.1) / 2) := by
  refine ⟨fun h => (square_phase_halves h).1, ?_⟩
  intro h
  obtain ⟨a, ha⟩ := h
  change z.1^2 + z.2^2 = 1 at hz
  by_cases ha0 : a = 0
  · have hx : z.1 = -1 := by rw [ha0] at ha; linarith
    have hy : z.2^2 = 0 := by rw [hx] at hz; nlinarith only [hz]
    refine ⟨(0, 1), by norm_num [normSq], ?_⟩
    apply Prod.ext
    · norm_num [gaussianMul, hx]
    · norm_num [gaussianMul, (sq_eq_zero_iff.mp hy)]
  · let b := z.2 / (2*a)
    have hn : (2*a) ≠ 0 := mul_ne_zero (by norm_num) ha0
    have hab : 2*a*b = z.2 := by dsimp [b]; field_simp
    have ha₂ : (2*a)^2 = 2*(1+z.1) := by nlinarith only [ha]
    have hb : b^2 = (1-z.1)/2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hn)
      calc
        (2*a)^2*b^2 = (2*a*b)^2 := by ring
        _ = z.2^2 := by rw [hab]
        _ = (2*a)^2*((1-z.1)/2) := by rw [ha₂]; nlinarith only [hz]
    refine ⟨(a, b), ?_, ?_⟩
    · dsimp [normSq]
      nlinarith only [ha, hb]
    · apply Prod.ext
      · dsimp [gaussianMul]
        nlinarith only [ha, hb]
      · dsimp [gaussianMul]
        nlinarith only [hab]

def unitNormal (D : Point) (length : ℚ) : Point := (D.1 / length, -D.2 / length)

private theorem square_phase_of_normal {D : Point} {L : ℚ} (hL : 0 < L)
    (hnorm : L^2 = normSq D) (hs : IsSquare ((1 + D.1 / L) / 2)) :
    SquarePhase (unitNormal D L) := by
  have hn : L ≠ 0 := hL.ne'
  apply (square_phase_iff_half_real (z := unitNormal D L) ?_).mpr hs
  dsimp [normSq, unitNormal] at *
  field_simp
  nlinarith only [hnorm]

private theorem imag_normal_mul (D E : Point) (L : ℚ) :
    (gaussianMul (unitNormal D L) E).2 = cross D E / L := by
  dsimp [unitNormal, gaussianMul, cross]
  ring

/-- For a nonzero error vector, a square-unit rotation with real rotated
error exists exactly when its length and the indicated half-real square
root are rational. The positive-length normal itself gives that rotation. -/
theorem square_rotation_iff (D : Point) (hD : D ≠ (0, 0)) :
    (∃ v : Point, SquarePhase v ∧ (gaussianMul v D).2 = 0) ↔
      ∃ L : ℚ, 0 < L ∧ L^2 = normSq D ∧ IsSquare ((1 + D.1 / L) / 2) := by
  constructor
  · rintro ⟨v, hv, him⟩
    let r := (gaussianMul v D).1
    have hunit := square_phase_norm hv
    have hnorm := normSq_gaussianMul v D
    rw [hunit, one_mul] at hnorm
    change r^2 + (gaussianMul v D).2^2 = normSq D at hnorm
    rw [him] at hnorm
    have hr : r^2 = normSq D := by simpa using hnorm
    have hn : r ≠ 0 := by
      intro hz
      have h : D.1^2 + D.2^2 = 0 := by simpa [hz, normSq] using hr.symm
      apply hD
      exact Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg D.2]))
        (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg D.1]))
    have hx : D.1 = v.1 * r := by
      dsimp [r, gaussianMul]
      dsimp [gaussianMul] at him
      change v.1^2 + v.2^2 = 1 at hunit
      linear_combination -D.1 * hunit + v.2 * him
    refine ⟨|r|, abs_pos.mpr hn, by rwa [sq_abs], ?_⟩
    obtain ⟨hplus, hminus⟩ := square_phase_halves hv
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h, hx, mul_div_cancel_right₀ _ hn]
      exact hplus
    · rw [abs_of_nonpos h, hx, div_neg, mul_div_cancel_right₀ _ hn]
      simpa only [sub_eq_add_neg] using hminus
  · rintro ⟨L, hL, hnorm, hs⟩
    refine ⟨unitNormal D L, square_phase_of_normal hL hnorm hs, ?_⟩
    simp [imag_normal_mul, cross, mul_comm]

/-- Two signed projection relations admit a common square-unit rotation
precisely when their errors are collinear and the first nonzero error
passes the reconstruction test. -/
theorem common_square_rotation_iff (D E : Point) (hD : D ≠ (0, 0)) :
    (∃ v : Point, SquarePhase v ∧ (gaussianMul v D).2 = 0 ∧ (gaussianMul v E).2 = 0) ↔
      cross D E = 0 ∧ ∃ L : ℚ,
        0 < L ∧ L^2 = normSq D ∧ IsSquare ((1 + D.1 / L) / 2) := by
  constructor
  · rintro ⟨v, hv, hDi, hEi⟩
    refine ⟨?_, (square_rotation_iff D hD).mp ⟨v, hv, hDi⟩⟩
    dsimp [gaussianMul] at hDi hEi
    have hx : v.1 * cross D E = 0 := by
      unfold cross
      linear_combination D.1*hEi - E.1*hDi
    have hy : v.2 * cross D E = 0 := by
      unfold cross
      linear_combination E.2*hDi - D.2*hEi
    by_contra hn
    have hu := square_phase_norm hv
    dsimp [normSq] at hu
    simp [(mul_eq_zero.mp hx).resolve_right hn, (mul_eq_zero.mp hy).resolve_right hn] at hu
  · rintro ⟨hcross, L, hL, hnorm, hs⟩
    refine ⟨unitNormal D L, square_phase_of_normal hL hnorm hs, ?_, ?_⟩
    · simp [imag_normal_mul, cross, mul_comm]
    · rw [imag_normal_mul, hcross, zero_div]

/-- Three rational unit vectors, the first equal to 1, cannot have
zero sum. The two other vectors would have real part `-1/2`. -/
theorem unit_sum_ne_zero {p q : Point} (hp : normSq p = 1) (hq : normSq q = 1) :
    (1 + p.1 + q.1, p.2 + q.2) ≠ ((0, 0) : Point) := by
  intro h
  have hr : q.1 = -1-p.1 := by have H := congrArg Prod.fst h; dsimp at H; linarith
  have hi : q.2 = -p.2 := by have H := congrArg Prod.snd h; dsimp at H; linarith
  dsimp [normSq] at hp hq
  rw [hr, hi] at hq
  have hs : p.1 = -1/2 := by nlinarith only [hp, hq]
  rw [hs] at hp
  have h3 : IsSquare (3 : ℚ) := ⟨2*p.2, by nlinarith only [hp]⟩
  exact (by decide +kernel : ¬ IsSquare (3 : ℚ)) h3

/-- In a nondegenerate four-offset layout, an additive triple can be
completed only by choosing one of its three unordered pairs as corners. -/
theorem corners_of_completed_triple {A B x y z : ℚ}
    (hA : 0 < A) (hAB : A < B) (hneq : B ≠ 2*A)
    (hxy : x < y) (hyz : y < z) (hs : x+y = z)
    (hx : x = A ∨ x = B ∨ x = A+B ∨ x = B-A)
    (hy : y = A ∨ y = B ∨ y = A+B ∨ y = B-A)
    (hz : z = A ∨ z = B ∨ z = A+B ∨ z = B-A) :
    (A = x ∧ B = y) ∨ (A = x ∧ B = z) ∨ (A = y ∧ B = z) := by
  rcases hx with hx | hx | hx | hx <;>
    rcases hy with hy | hy | hy | hy <;>
    rcases hz with hz | hz | hz | hz <;> subst x <;> subst y <;> subst z
  all_goals first
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    | exfalso; linarith
    | exfalso; apply hneq; linarith

#print axioms imag_is_projection
#print axioms square_phase_mul
#print axioms square_phase_imag_pairs
#print axioms square_phase_iff_half_real
#print axioms square_rotation_iff
#print axioms common_square_rotation_iff
#print axioms unit_sum_ne_zero
#print axioms corners_of_completed_triple

end MagicSquares.Witness.Rotation
