import MagicSquareResearch.GridCollisions
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.NumberTheory.Real.Irrational

/-! Arithmetic inputs for the common-model surface `X₀ + X₂ = 2X₁` in `E³`,
`E : Y² = X³ − X`, obtained by transferring the cube workshop's twist lift.

* `official_implies_common_model`: a full square gives three rational abscissae in
  arithmetic progression on one quadratic twist of `E`, for its rows and for its columns,
  with the split two-descent squares and the nondegeneracy facts used for the coset
  classification.
* `gaussian_two_ratio`, `pole_balance`, `unit_balance`: the pointwise polar-coefficient
  case analysis over `End(E) = ℤ[i]`.
* `cm_coset`: the CM coset `(P, (0,0), [i]P)` lies on the surface; it has `X₁ = 0`.

Faltings, Habegger and the geometric parts of the classification are written arguments. -/

namespace MagicSquareCubeTransfer
open MagicSquareCenter MagicSquareCollisions

/-- Middles of the three grid lines of difference `b`: `m − a`, `m`, `m + a`. -/
def middle (m a : ℤ) : Fin 3 → ℤ := ![m - a, m, m + a]

/-- The split two-descent data for three progressions of squares with common difference `b`
and middles `x i`, moved to the common model by `X = x/b`. -/
theorem progression_points {b : ℤ} (hb : b ≠ 0) {x : Fin 3 → ℤ}
    (hsq : ∀ i, PositiveSquare (x i - b) ∧ PositiveSquare (x i) ∧ PositiveSquare (x i + b)) :
    ∃ W : Fin 3 → ℚ, ∀ i,
      (b : ℚ) * (W i)^2 = ((x i : ℚ)/b)^3 - (x i : ℚ)/b ∧
      IsSquare ((b : ℚ) * ((x i : ℚ)/b)) ∧
      IsSquare ((b : ℚ) * ((x i : ℚ)/b - 1)) ∧
      IsSquare ((b : ℚ) * ((x i : ℚ)/b + 1)) := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  choose r hr using fun i => (hsq i).1.2
  choose s hs using fun i => (hsq i).2.1.2
  choose t ht using fun i => (hsq i).2.2.2
  refine ⟨fun i => (r i : ℚ) * s i * t i / (b : ℚ)^2, fun i => ?_⟩
  have e1 : (x i : ℚ) - b = (r i : ℚ) * r i := by
    have := hr i; rw [sq] at this; exact_mod_cast this
  have e2 : (x i : ℚ) = (s i : ℚ) * s i := by
    have := hs i; rw [sq] at this; exact_mod_cast this
  have e3 : (x i : ℚ) + b = (t i : ℚ) * t i := by
    have := ht i; rw [sq] at this; exact_mod_cast this
  have c1 : (b : ℚ) * ((x i : ℚ)/b) = x i := mul_div_cancel₀ _ hbq
  have c2 : (b : ℚ) * ((x i : ℚ)/b - 1) = (x i : ℚ) - b := by
    rw [mul_sub, c1, mul_one]
  have c3 : (b : ℚ) * ((x i : ℚ)/b + 1) = (x i : ℚ) + b := by
    rw [mul_add, c1, mul_one]
  refine ⟨?_, ⟨(s i : ℚ), c1.trans e2⟩, ⟨(r i : ℚ), c2.trans e1⟩, ⟨(t i : ℚ), c3.trans e3⟩⟩
  have key : ((r i : ℚ) * s i * t i)^2 = ((x i : ℚ) - b) * x i * ((x i : ℚ) + b) := by
    rw [mul_pow, mul_pow, sq, sq, sq, ← e1, ← e2, ← e3]
  have lhs : (b : ℚ) * ((r i : ℚ) * s i * t i / (b : ℚ)^2)^2 =
      ((r i : ℚ) * s i * t i)^2 / (b : ℚ)^3 := by
    field_simp <;> ring
  rw [lhs, key]
  field_simp <;> ring

/-- The nine grid entries read as three progressions of difference `b` (grid rows of the
normal form) and as three progressions of difference `a` (its columns). -/
theorem line_squares {m a b : ℤ} (sq : ∀ i j, PositiveSquare (grid m a b i j)) :
    (∀ i, PositiveSquare (middle m a i - b) ∧ PositiveSquare (middle m a i) ∧
      PositiveSquare (middle m a i + b)) ∧
    (∀ i, PositiveSquare (middle m b i - a) ∧ PositiveSquare (middle m b i) ∧
      PositiveSquare (middle m b i + a)) := by
  have g (i j : Fin 3) (z : ℤ) (h : grid m a b i j = z) : PositiveSquare z := h ▸ sq i j
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
  · exact ⟨g 0 1 _ (by simp [grid, middle] <;> omega), g 2 2 _ (by simp [grid, middle]),
      g 1 0 _ (by simp [grid, middle] <;> omega)⟩
  · exact ⟨g 2 0 _ (by simp [grid, middle]), g 1 1 _ (by simp [grid, middle]),
      g 0 2 _ (by simp [grid, middle])⟩
  · exact ⟨g 1 2 _ (by simp [grid, middle] <;> omega), g 0 0 _ (by simp [grid, middle]),
      g 2 1 _ (by simp [grid, middle] <;> omega)⟩
  · exact ⟨g 0 1 _ (by simp [grid, middle] <;> omega), g 2 0 _ (by simp [grid, middle]),
      g 1 2 _ (by simp [grid, middle] <;> omega)⟩
  · exact ⟨g 2 2 _ (by simp [grid, middle]), g 1 1 _ (by simp [grid, middle]),
      g 0 0 _ (by simp [grid, middle])⟩
  · exact ⟨g 1 0 _ (by simp [grid, middle] <;> omega), g 0 2 _ (by simp [grid, middle]),
      g 2 1 _ (by simp [grid, middle] <;> omega)⟩

/-- The data on one common-model surface for a single axis: three abscissae in arithmetic
progression on the twist by `d`, each with split two-descent squares, with nonzero middle
and no collision with the middle. -/
def AxisData (d : ℤ) (X : Fin 3 → ℚ) : Prop :=
  d ≠ 0 ∧ X 0 + X 2 = 2 * X 1 ∧ X 1 ≠ 0 ∧ X 0 ≠ X 1 ∧ X 1 ≠ X 2 ∧
  ∀ i, (∃ W : ℚ, (d : ℚ) * W^2 = (X i)^3 - X i) ∧
    IsSquare ((d : ℚ) * X i) ∧ IsSquare ((d : ℚ) * (X i - 1)) ∧ IsSquare ((d : ℚ) * (X i + 1))

private theorem axis_data {m a b : ℤ} (hm : 0 < m) (ha : a ≠ 0) (hb : b ≠ 0)
    (sq : ∀ i, PositiveSquare (middle m a i - b) ∧ PositiveSquare (middle m a i) ∧
      PositiveSquare (middle m a i + b)) :
    AxisData b (fun i => (middle m a i : ℚ) / b) := by
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨W, hW⟩ := progression_points hb sq
  have m0 : middle m a 0 = m - a := rfl
  have m1 : middle m a 1 = m := rfl
  have m2 : middle m a 2 = m + a := rfl
  refine ⟨hb, ?_, ?_, ?_, ?_, fun i => ⟨⟨W i, (hW i).1⟩, (hW i).2⟩⟩
  · show ((middle m a 0 : ℤ) : ℚ) / b + ((middle m a 2 : ℤ) : ℚ) / b =
      2 * (((middle m a 1 : ℤ) : ℚ) / b)
    rw [m0, m1, m2]; push_cast; ring
  · show ((middle m a 1 : ℤ) : ℚ) / b ≠ 0
    rw [m1]; exact div_ne_zero hmq hbq
  · show ((middle m a 0 : ℤ) : ℚ) / b ≠ ((middle m a 1 : ℤ) : ℚ) / b
    rw [m0, m1, Ne, div_left_inj' hbq]; push_cast; intro h; exact haq (by linarith)
  · show ((middle m a 1 : ℤ) : ℚ) / b ≠ ((middle m a 2 : ℤ) : ℚ) / b
    rw [m1, m2, Ne, div_left_inj' hbq]; push_cast; intro h; exact haq (by linarith)

/-- A full square puts its three rows on the twist by the column offset `b` and its three
columns on the twist by `a`, each as an admissible point of the common-model surface. -/
theorem official_implies_common_model :
    (type_of% @MagicSquares.exists_magic_square_squares) →
      ∃ (e : ℕ) (a b : ℤ), 0 < e ∧ a ≠ 0 ∧ b ≠ 0 ∧
        AxisData b (fun i => (middle ((e : ℤ)^2) a i : ℚ) / b) ∧
        AxisData a (fun i => (middle ((e : ℤ)^2) b i : ℚ) / a) := by
  intro h
  obtain ⟨e, a, b, he, ha, hb, sq⟩ := official_iff_nonzero_offsets.mp h
  have hm : 0 < (e : ℤ)^2 := pow_pos (by exact_mod_cast he) 2
  obtain ⟨rows, cols⟩ := line_squares sq
  exact ⟨e, a, b, he, ha, hb, axis_data hm ha hb rows, axis_data hm hb ha cols⟩

-- Polar coefficients over `End(E) = ℤ[i]`.

/-- `√2` is irrational, in the form used below. -/
theorem sq_eq_two_mul_sq {c a : ℤ} (h : c^2 = 2 * a^2) : a = 0 := by
  by_contra ha
  have hc : c ≠ 0 := by
    rintro rfl
    exact ha (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by linarith))
  have ha' : (0 : ℝ) < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  have hc' : (0 : ℝ) < |(c : ℝ)| := abs_pos.mpr (by exact_mod_cast hc)
  have ha2 : (a : ℝ) * a ≠ 0 := mul_self_ne_zero.mpr (by exact_mod_cast ha)
  have hr : (c : ℝ)^2 = 2 * (a : ℝ)^2 := by exact_mod_cast h
  exact irrational_sqrt_two ⟨(|c| : ℚ) / |a|, by
    push_cast
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos hc' ha'), div_mul_div_comm,
      abs_mul_abs_self, abs_mul_abs_self, div_eq_iff ha2]
    linear_combination hr⟩

/-- In coordinates: `(c+di)² = 2s(a+bi)²` with `s = ±1` forces all four integers to vanish. -/
theorem int_two_ratio {a b c d s : ℤ} (hs : s = 1 ∨ s = -1)
    (h1 : c^2 - d^2 = 2 * s * (a^2 - b^2)) (h2 : c * d = 2 * s * (a * b)) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have s2 : s^2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hn : (c^2 + d^2)^2 = (2 * (a^2 + b^2))^2 := by
    linear_combination (c^2 - d^2 + 2 * s * (a^2 - b^2)) * h1
      + 4 * (c * d + 2 * s * (a * b)) * h2 + (4 * (a^2 + b^2)^2) * s2
  have hsum : c^2 + d^2 = 2 * (a^2 + b^2) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp hn
  have z (u : ℤ) (hu : u^2 = 0) : u = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hu
  rcases hs with rfl | rfl
  · have a0 := sq_eq_two_mul_sq (c := c) (a := a) (by linarith)
    have b0 := sq_eq_two_mul_sq (c := d) (a := b) (by linarith)
    subst a0 b0
    exact ⟨rfl, rfl, z c (by linarith), z d (by linarith)⟩
  · have a0 := sq_eq_two_mul_sq (c := d) (a := a) (by linarith)
    have b0 := sq_eq_two_mul_sq (c := c) (a := b) (by linarith)
    subst a0 b0
    exact ⟨rfl, rfl, z c (by linarith), z d (by linarith)⟩

/-- Neither `2` nor `−2` is the square of a ratio in `ℚ(i)`: `β² = ±2α²` in `ℤ[i]`
forces `α = 0`. -/
theorem gaussian_two_ratio {α β : GaussianInt}
    (h : β^2 = 2 * α^2 ∨ β^2 = -(2 * α^2)) : α = 0 := by
  have key (s : ℤ) (hs : s = 1 ∨ s = -1) (hb : β^2 = (s : GaussianInt) * (2 * α^2)) :
      α = 0 := by
    have h1 := congrArg Zsqrtd.re hb
    have h2 := congrArg Zsqrtd.im hb
    simp only [sq, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_ofNat, Zsqrtd.im_ofNat,
      Zsqrtd.re_intCast, Zsqrtd.im_intCast, Nat.cast_ofNat] at h1 h2
    have h2' : β.re * β.im = 2 * s * (α.re * α.im) := by
      have : 2 * (β.re * β.im) = 2 * (2 * s * (α.re * α.im)) := by linear_combination h2
      exact mul_left_cancel₀ (by norm_num) this
    obtain ⟨a0, b0, -, -⟩ := int_two_ratio (a := α.re) (b := α.im) (c := β.re) (d := β.im)
      hs (by linear_combination h1) h2'
    exact Zsqrtd.ext (by simp [a0]) (by simp [b0])
  rcases h with h | h
  · exact key 1 (Or.inl rfl) (by rw [h]; simp)
  · exact key (-1) (Or.inr rfl) (by rw [h]; simp)

/-- Pointwise polar balance for `x(αs+p) + x(γs+r) = 2x(βs+q)` at one point of the
parameter curve, after clearing the denominators `α²β²γ²`. The flags say which of the
three functions has a pole there; a pole of `x∘(κ·+t)` has leading coefficient `1/κ²`.
Unless `γ² = −α²` the three flags agree; if `γ² = −α²` the middle function has no pole. -/
theorem pole_balance {α β γ : GaussianInt} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (pa pb pc : Bool)
    (h : cond pa (γ^2 * β^2) 0 + cond pc (α^2 * β^2) 0 = cond pb (2 * α^2 * γ^2) 0) :
    (γ^2 + α^2 ≠ 0 → pa = pb ∧ pc = pb) ∧ (γ^2 + α^2 = 0 → pb = false) := by
  have two : (2 : GaussianInt) ≠ 0 := by
    intro e; have := congrArg Zsqrtd.re e; simp at this
  have A : γ^2 * β^2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hγ) (pow_ne_zero 2 hβ)
  have B : α^2 * β^2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hα) (pow_ne_zero 2 hβ)
  have C : 2 * α^2 * γ^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two (pow_ne_zero 2 hα)) (pow_ne_zero 2 hγ)
  have D : γ^2 * β^2 ≠ 2 * α^2 * γ^2 := fun e => hα (gaussian_two_ratio (α := α) (β := β) (Or.inl
    (mul_left_cancel₀ (pow_ne_zero 2 hγ) (by linear_combination e))))
  have E : α^2 * β^2 ≠ 2 * α^2 * γ^2 := fun e => hγ (gaussian_two_ratio (α := γ) (β := β) (Or.inl
    (mul_left_cancel₀ (pow_ne_zero 2 hα) (by linear_combination e))))
  have F (hs : γ^2 + α^2 ≠ 0) : γ^2 * β^2 + α^2 * β^2 ≠ 0 := fun e =>
    hs (mul_right_cancel₀ (pow_ne_zero 2 hβ) (by linear_combination e))
  have G (hs : γ^2 + α^2 = 0) : γ^2 * β^2 + α^2 * β^2 ≠ 2 * α^2 * γ^2 := fun e =>
    C (by linear_combination -e + β^2 * hs)
  cases pa <;> cases pb <;> cases pc <;>
    simp only [cond_true, cond_false, add_zero, zero_add] at h <;>
    refine ⟨fun hs => ?_, fun hs => ?_⟩ <;>
    first
      | rfl
      | exact ⟨rfl, rfl⟩
      | exact absurd h A
      | exact absurd h B
      | exact absurd h.symm C
      | exact absurd h D
      | exact absurd h E
      | exact absurd h (F hs)
      | exact absurd h (G hs)

/-- When all three pole sets coincide, `β = εα`, `γ = ε'α` with units, and the balance
`1 + ε'⁻² = 2ε⁻²` reads `1 + v = 2u` for `u = ε⁻²`, `v = ε'⁻²` in `{1, −1}`. -/
theorem unit_balance {u v : GaussianInt} (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1)
    (h : 1 + v = 2 * u) : u = 1 ∧ v = 1 := by
  have two : (2 : GaussianInt) ≠ 0 := by
    intro e; have := congrArg Zsqrtd.re e; simp at this
  have four : (4 : GaussianInt) ≠ 0 := by
    intro e; have := congrArg Zsqrtd.re e; simp at this
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · exact (two (by linear_combination -h)).elim
  · exact (four (by linear_combination h)).elim
  · exact (two (by linear_combination h)).elim

/-- The CM coset: `[i]` acts by `(X,Y) ↦ (−X, iY)`, so `(P, (0,0), [i]P)` satisfies the
progression with middle abscissa zero. For a full square the middle is `m/b ≠ 0`. -/
theorem cm_coset {R : Type*} [CommRing R] {ι X Y : R} (hι : ι^2 = -1)
    (h : Y^2 = X^3 - X) :
    (ι * Y)^2 = (-X)^3 - (-X) ∧ X + (-X) = 2 * 0 ∧ (0 : R)^3 - 0 = 0 := by
  refine ⟨?_, by ring, by ring⟩
  rw [mul_pow, hι, h]; ring

#print axioms progression_points
#print axioms line_squares
#print axioms official_implies_common_model
#print axioms sq_eq_two_mul_sq
#print axioms int_two_ratio
#print axioms gaussian_two_ratio
#print axioms pole_balance
#print axioms unit_balance
#print axioms cm_coset

end MagicSquareCubeTransfer
