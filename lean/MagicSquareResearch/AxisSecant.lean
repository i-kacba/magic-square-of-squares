import MagicSquareResearch.CubeTransfer
import MagicSquareResearch.SeedOrbitGroupLaw

/-! The two physical axes of a magic square have no rational secant through
their three points, with any choices of signs for the ordinates. -/

namespace MagicSquareAxisSecant

open MagicSquareCenter MagicSquareCollisions
open MagicSquareCubeTransfer (middle line_squares)
open MagicSquareCoupledAbscissa
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

/-- In order, the midpoints of the three parallel progressions of squares. -/
def abscissa (e a : ℚ) : Fin 3 → ℚ := ![e^2 - a, e^2, e^2 + a]

/-- Equations on the unscaled congruent-number curve. -/
def OnAxis (e a b : ℚ) (y : Fin 3 → ℚ) : Prop :=
  ∀ i, (y i)^2 = (abscissa e a i)^3 - b^2 * abscissa e a i

/-- This rules out vertical lines as well as lines of finite slope. -/
def Noncollinear (x y : Fin 3 → ℚ) : Prop :=
  ¬ ∃ A B C : ℚ, (A ≠ 0 ∨ B ≠ 0) ∧ ∀ i, A * x i + B * y i = C

private theorem slope_sq_ne {s e : ℚ} (he : e ≠ 0) : s^2 ≠ 3 * e^2 := by
  intro h
  refine (by decide +kernel : ¬ IsSquare (3 : ℚ)) ⟨s / e, ?_⟩
  rw [← sq, div_pow, eq_div_iff (pow_ne_zero _ he)]
  exact h.symm

/-- The second difference along a putative line forces its slope squared to be
three times the middle abscissa. -/
theorem not_collinear {e a b : ℚ} (he : e ≠ 0) (ha : a ≠ 0)
    {y : Fin 3 → ℚ} (h : OnAxis e a b y) : Noncollinear (abscissa e a) y := by
  rintro ⟨A, B, C, hn, line⟩
  by_cases hB : B = 0
  · have l0 := line 0
    have l1 := line 1
    simp [hB, abscissa] at l0 l1
    exact mul_ne_zero (hn.resolve_right (fun h => h hB)) ha (by linear_combination l1 - l0)
  · let s := -A / B
    let c := C / B
    have line' (i : Fin 3) : y i = s * abscissa e a i + c := by
      dsimp [s, c]
      rw [div_mul_eq_mul_div, ← add_div, eq_div_iff hB]
      linear_combination line i
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp [line', abscissa] at h0 h1 h2
    have hs : (2 * a^2) * s^2 = (2 * a^2) * (3 * e^2) := by
      linear_combination h0 + h2 - 2 * h1
    exact slope_sq_ne he (mul_left_cancel₀ (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hs)

/-- The affine point at an abscissa and ordinate on the physical curve. -/
def point {b : ℚ} (hb : b ≠ 0) {x y : ℚ} (h : y^2 = x^3 - b^2 * x) :
    (SeedOrbit.curve (-(b^2))).Point :=
  .some x y (by
    let _ := SeedOrbit.curve_elliptic (neg_ne_zero.mpr (pow_ne_zero 2 hb))
    apply (SeedOrbit.curve (-(b^2))).equation_iff_nonsingular.mp
    rw [equation_iff]
    simp [SeedOrbit.curve]
    linear_combination h)

/-- The last point differs from all four signed sums of the first two in the
affine elliptic-curve group. -/
theorem not_signed_sum {e a b : ℚ} (he : e ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    {y : Fin 3 → ℚ} (h : OnAxis e a b y) (s t : Bool) :
    point hb (h 2) ≠ cond s (-(point hb (h 0))) (point hb (h 0)) +
      cond t (-(point hb (h 1))) (point hb (h 1)) := by
  have hx : abscissa e a 0 ≠ abscissa e a 1 := by
    intro eq
    simp [abscissa] at eq
    exact ha eq
  have noAdd {u v : ℚ}
      {hu : (SeedOrbit.curve (-(b^2))).Nonsingular (abscissa e a 0) u}
      {hv : (SeedOrbit.curve (-(b^2))).Nonsingular (abscissa e a 1) v} :
      point hb (h 2) ≠ Point.some _ _ hu + Point.some _ _ hv := by
    intro eq
    rw [point, add_of_X_ne hx, Point.some.injEq] at eq
    let l := (SeedOrbit.curve (-(b^2))).slope (abscissa e a 0) (abscissa e a 1) u v
    have hX : e^2 + a = l^2 - (e^2 - a) - e^2 := by
      simpa [addX, SeedOrbit.curve, abscissa, l] using eq.1
    exact slope_sq_ne (s := l) he (by linear_combination -hX)
  cases s <;> cases t <;> simp only [cond_true, cond_false] <;> exact noAdd

/-- A physical axis has rational ordinates, and every choice satisfies the two
secant obstructions. -/
structure PhysicalAxis (e a b : ℚ) : Prop where
  step_ne : a ≠ 0
  curve_ne : b ≠ 0
  ordinates : ∃ y : Fin 3 → ℚ, OnAxis e a b y
  noncollinear : ∀ {y : Fin 3 → ℚ}, OnAxis e a b y → Noncollinear (abscissa e a) y
  signed_sum_free : ∀ {y : Fin 3 → ℚ} (h : OnAxis e a b y) (s t : Bool),
    point curve_ne (h 2) ≠ cond s (-(point curve_ne (h 0))) (point curve_ne (h 0)) +
      cond t (-(point curve_ne (h 1))) (point curve_ne (h 1))

private theorem physical_axis {e : ℕ} {a b : ℤ} (he : 0 < e) (ha : a ≠ 0) (hb : b ≠ 0)
    (hsq : ∀ i, PositiveSquare (middle ((e : ℤ)^2) a i - b) ∧
      PositiveSquare (middle ((e : ℤ)^2) a i) ∧
      PositiveSquare (middle ((e : ℤ)^2) a i + b)) :
    PhysicalAxis (e : ℚ) (a : ℚ) (b : ℚ) := by
  have heq : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  refine ⟨haq, hbq, ?_, fun h => not_collinear heq haq h, not_signed_sum heq haq hbq⟩
  choose r hr using fun i => (hsq i).1.2
  choose s hs using fun i => (hsq i).2.1.2
  choose t ht using fun i => (hsq i).2.2.2
  refine ⟨fun i => (r i : ℚ) * s i * t i, fun i => ?_⟩
  have hx : (middle ((e : ℤ)^2) a i : ℚ) = abscissa (e : ℚ) (a : ℚ) i := by
    fin_cases i <;> simp [middle, abscissa]
  have h0 : (r i : ℚ)^2 = abscissa (e : ℚ) (a : ℚ) i - b := by
    rw [← hx]
    exact_mod_cast (hr i).symm
  have h1 : (s i : ℚ)^2 = abscissa (e : ℚ) (a : ℚ) i := by
    rw [← hx]
    exact_mod_cast (hs i).symm
  have h2 : (t i : ℚ)^2 = abscissa (e : ℚ) (a : ℚ) i + b := by
    rw [← hx]
    exact_mod_cast (ht i).symm
  rw [mul_pow, mul_pow, h0, h1, h2]
  ring

/-- The two axes of the supplied board, in its original scale. The offsets are
the differences of the two top corners from the center. -/
theorem both_axes_of_lines {g : Fin 3 → Fin 3 → ℤ} {s : ℤ} {e : ℕ}
    (lines : Lines g s) (center : g 1 1 = (e : ℤ)^2) (distinct : g.Injective2)
    (sq : ∀ i j, PositiveSquare (g i j)) :
    let a : ℤ := g 0 0 - g 1 1
    let b : ℤ := g 0 2 - g 1 1
    PhysicalAxis (e : ℚ) (a : ℚ) (b : ℚ) ∧ PhysicalAxis (e : ℚ) (b : ℚ) (a : ℚ) := by
  have normal := ((lines_iff g s).mp lines).2.trans
    (congrArg (fun m => grid m (g 0 0 - g 1 1) (g 0 2 - g 1 1)) center)
  have he : 0 < e := Nat.pos_of_ne_zero (fun hz => by simpa [center, hz] using (sq 1 1).1)
  have gsq : ∀ i j, PositiveSquare
      (grid ((e : ℤ)^2) (g 0 0 - g 1 1) (g 0 2 - g 1 1) i j) := by
    rw [← normal]
    exact sq
  obtain ⟨ha, hb⟩ := (distinct_iff gsq).mp (by rwa [← normal])
  obtain ⟨rows, cols⟩ := line_squares gsq
  exact ⟨physical_axis he ha hb rows, physical_axis he hb ha cols⟩

/-- The exact upstream existence proposition supplies both physical axes. -/
theorem official_has_both_axes : (type_of% @MagicSquares.exists_magic_square_squares) →
    ∃ (e : ℕ) (a b : ℤ), 0 < e ∧
      PhysicalAxis (e : ℚ) (a : ℚ) (b : ℚ) ∧ PhysicalAxis (e : ℚ) (b : ℚ) (a : ℚ) := by
  intro h
  obtain ⟨e, a, b, he, ha, hb, sq⟩ := official_iff_nonzero_offsets.mp h
  obtain ⟨rows, cols⟩ := line_squares sq
  exact ⟨e, a, b, he, physical_axis he ha hb rows, physical_axis he hb ha cols⟩

#print axioms not_collinear
#print axioms not_signed_sum
#print axioms both_axes_of_lines
#print axioms official_has_both_axes

end MagicSquareAxisSecant
