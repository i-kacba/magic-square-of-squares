import Mathlib

/-! Algebraic checks for the residual character argument after a pair relation. -/

namespace SixAxisPairResidual

def numerator {K : Type*} [CommRing K] (x y i j k e : K) : K :=
  (x + e) * (y + k) - (k - i) * (e - j)

theorem residual_numerator {K : Type*} [CommRing K] {r t x y i j k e : K}
    (hx : x = r + i * t) (hy : y * t = r + j) :
    (y + i) * (r + k * t + e) = numerator x y i j k e := by
  rw [numerator, hx]
  linear_combination (k - i) * hy

theorem numerator_at_y_boundary {K : Type*} [CommRing K] (x i j k e : K) :
    numerator x (-i) i j k e = (k - i) * (x + j) := by
  unfold numerator
  ring

theorem numerator_at_x_boundary {K : Type*} [CommRing K] (y i j k e : K) :
    numerator (-j) y i j k e = (e - j) * (y + i) := by
  unfold numerator
  ring

theorem opposite_zero_recovery {K : Type*} [Field K] {r t i j k l u v : K}
    (ht : t ≠ 0) (hkl : l - k ≠ 0)
    (h₁ : r + k * t + u = 0) (h₂ : r + l * t + v = 0) :
    t = (u - v) / (l - k) ∧
      r + i * t = (i - k) * t - u ∧ (r + j) / t = -k + (j - u) / t := by
  refine ⟨(eq_div_iff hkl).mpr ?_, ?_, ?_⟩
  · linear_combination h₂ - h₁
  · linear_combination h₁
  · field_simp [ht]
    linear_combination h₁

def axis (i : Fin 3) : ℚ := (i.val : ℚ) - 1

def remaining (i : Fin 3) : ℚ × ℚ := ![(0, 1), (-1, 1), (-1, 0)] i

/-- Abscissae of the selected pair at the two opposite-cell intersections. -/
def intersectionAbscissae (i j : Fin 3) : (ℚ × ℚ) × (ℚ × ℚ) :=
  let (k, l) := remaining i
  let (u, v) := remaining j
  let t := (v - u) / (l - k)
  (((axis i - k) * (-t) - u, -k + (axis j - u) / (-t)),
   ((axis i - k) * t - v, -k + (axis j - v) / t))

def intersectionTable (i j : Fin 3) : (ℚ × ℚ) × (ℚ × ℚ) :=
  ![![((1, 1), (-2, -2)), ((3, -1 / 2), (-3, -1 / 2)), ((2, -2), (-1, 1))],
    ![((-1 / 2, 3), (-1 / 2, -3)), ((0, 0), (0, 0)), ((1 / 2, -3), (1 / 2, 3))],
    ![((-2, 2), (1, -1)), ((-3, 1 / 2), (3, 1 / 2)), ((-1, -1), (2, 2))]] i j

theorem intersection_table (i j : Fin 3) :
    intersectionAbscissae i j = intersectionTable i j := by
  fin_cases i <;> fin_cases j <;> norm_num [intersectionAbscissae, intersectionTable, axis, remaining]

def branchValue (x : ℚ) : Prop := x = -1 ∨ x = 0 ∨ x = 1

def specialValue (x : ℚ) : Prop :=
  x = 2 ∨ x = -2 ∨ x = 3 ∨ x = -3 ∨ x = 1 / 2 ∨ x = -1 / 2

def bothBranch (p : ℚ × ℚ) : Prop := branchValue p.1 ∧ branchValue p.2

def bothSpecial (p : ℚ × ℚ) : Prop := specialValue p.1 ∧ specialValue p.2

def fixedAndFlipped (p q : ℚ × ℚ) : Prop :=
  (p.1 = q.1 ∧ (p.1 = 1 / 2 ∨ p.1 = -1 / 2) ∧ p.2 = -q.2 ∧ (p.2 = 3 ∨ p.2 = -3)) ∨
    (p.2 = q.2 ∧ (p.2 = 1 / 2 ∨ p.2 = -1 / 2) ∧ p.1 = -q.1 ∧ (p.1 = 3 ∨ p.1 = -3))

theorem diagonal_types (i j : Fin 3) :
    let (a, b) := intersectionAbscissae i j
    (bothBranch a ∨ bothSpecial a) ∧ (bothBranch b ∨ bothSpecial b) ∧
      (bothBranch a ∨ bothBranch b ∨ fixedAndFlipped a b) := by
  rw [intersection_table]
  fin_cases i <;> fin_cases j <;>
    norm_num [intersectionTable, bothBranch, bothSpecial, branchValue, specialValue, fixedAndFlipped]

def doublingAbscissa (x : ℚ) : ℚ := (x ^ 2 + 1) ^ 2 / (4 * x * (x ^ 2 - 1))

/-- The arithmetic input to Lutz--Nagell at the six non-branch candidates. -/
theorem twist_double_obstruction (x : ℚ) (hx : specialValue x) :
    ∃ d c : ℚ, (d = 6 ∨ d = -6) ∧ x ^ 3 - x = d * c ^ 2 ∧
      d * doublingAbscissa x = 25 / 4 := by
  rcases hx with hx | hx | hx | hx | hx | hx <;> subst x
  · exact ⟨6, 1, by norm_num [doublingAbscissa]⟩
  · exact ⟨-6, 1, by norm_num [doublingAbscissa]⟩
  · exact ⟨6, 2, by norm_num [doublingAbscissa]⟩
  · exact ⟨-6, 2, by norm_num [doublingAbscissa]⟩
  · exact ⟨-6, 1 / 4, by norm_num [doublingAbscissa]⟩
  · exact ⟨6, 1 / 4, by norm_num [doublingAbscissa]⟩

theorem twisted_double_not_integral : ¬ ∃ n : ℤ, (n : ℚ) = 25 / 4 := by
  rintro ⟨n, hn⟩
  have h : (n : ℚ) * 4 = 25 := (eq_div_iff (by norm_num)).mp hn
  have hz : n * 4 = 25 := by exact_mod_cast h
  omega

def rectParity (a b c d : ZMod 2) : Fin 4 → ZMod 2 :=
  ![a + b, c + d, a + c, b + d]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- Row and column incidence on the residual two-by-two rectangle. -/
theorem rectangle_three_equal :
    ∀ (a b c d : ZMod 2) (i j k : Fin 4), i ≠ j → i ≠ k → j ≠ k →
      rectParity a b c d i = rectParity a b c d j →
      rectParity a b c d i = rectParity a b c d k →
      a = d ∧ b = c ∧ ∀ l, rectParity a b c d l = rectParity a b c d i := by
  decide

theorem pure_axis_zero_parity (a b t : ZMod 2) (hb : b = 0)
    (he : a + t = b + t) : a = 0 := by
  simpa [hb] using he

theorem even_support_at_most_four {total among extra : ℕ}
    (h : total = among + extra) (h₁ : among ≤ 4) (h₂ : extra ≤ 1) (he : Even total) :
    total ≤ 4 := by
  obtain ⟨n, hn⟩ := he
  omega

theorem even_support_at_most_one_is_empty {n : ℕ} (h : n ≤ 1) (he : Even n) :
    n = 0 := by
  obtain ⟨m, hm⟩ := he
  omega

section SignComparison

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem fixed_partner_scalar_obstruction {a b e : R} {p q U : M}
    (h : b • p - a • q = U) (h' : b • p - a • (e • q) = U) :
    (a * (e - 1)) • q = 0 := by
  calc (a * (e - 1)) • q = a • (e • q) - a • q := by
        rw [mul_smul, sub_smul, one_smul, smul_sub]
    _ = (b • p - a • q) - (b • p - a • (e • q)) := by abel
    _ = 0 := by rw [h, h', sub_self]

theorem simultaneous_negation_constant {a b : R} {p q U : M}
    (h : b • p - a • q = U) (h' : b • (-p) - a • (-q) = U) :
    U + U = 0 := by
  have hn : b • (-p) - a • (-q) = -(b • p - a • q) := by
    simp only [smul_neg]
    abel
  rw [hn, h] at h'
  calc U + U = U + (-U) := congrArg (U + ·) h'.symm
    _ = 0 := add_neg_cancel U

end SignComparison

#print axioms residual_numerator
#print axioms numerator_at_y_boundary
#print axioms numerator_at_x_boundary
#print axioms opposite_zero_recovery
#print axioms intersection_table
#print axioms diagonal_types
#print axioms twist_double_obstruction
#print axioms twisted_double_not_integral
#print axioms rectangle_three_equal
#print axioms pure_axis_zero_parity
#print axioms even_support_at_most_four
#print axioms even_support_at_most_one_is_empty
#print axioms fixed_partner_scalar_obstruction
#print axioms simultaneous_negation_constant

end SixAxisPairResidual
