import Mathlib

/-! Bremner I, equations (2)–(4): doubling and the nine square entries.
The curve is written with the squared area parameter `c^2`. -/

namespace MagicSquares.Witness.Elliptic

def OnCurve (c x y : ℚ) : Prop := y^2 = x * (x^2 - c^2)

def centerRoot (c x y : ℚ) : ℚ := (x^2 + c^2) / (2*y)
def upperRoot (c x y : ℚ) : ℚ := (x^2 + 2*c*x - c^2) / (2*y)
def lowerRoot (c x y : ℚ) : ℚ := (x^2 - 2*c*x - c^2) / (2*y)
def doubledX (c x y : ℚ) : ℚ := (centerRoot c x y)^2

theorem tangent_doubled_x {c x y : ℚ} (h : OnCurve c x y) (hy : y ≠ 0) :
    ((3*x^2-c^2)/(2*y))^2 - 2*x = doubledX c x y := by
  dsimp [OnCurve] at h
  dsimp [doubledX, centerRoot]
  field_simp
  linear_combination -8*x*h

theorem doubled_pair_roots {c x y : ℚ} (h : OnCurve c x y) (hy : y ≠ 0) :
    (upperRoot c x y)^2 = doubledX c x y + c ∧
      (lowerRoot c x y)^2 = doubledX c x y - c := by
  dsimp [OnCurve] at h
  constructor
  · dsimp [upperRoot, doubledX, centerRoot]
    field_simp
    linear_combination -4*c*h
  · dsimp [lowerRoot, doubledX, centerRoot]
    field_simp
    linear_combination 4*c*h

theorem doubled_pair_positive {c x y : ℚ} (h : OnCurve c x y)
    (hc : c ≠ 0) (hy : y ≠ 0) :
    0 < doubledX c x y - c ∧ 0 < doubledX c x y ∧ 0 < doubledX c x y + c := by
  have hns : ¬ IsSquare (2 : ℚ) := by decide +kernel
  have hu : x^2 + 2*c*x - c^2 ≠ 0 := by
    intro hz
    apply hns
    refine ⟨(x+c)/c, ?_⟩
    field_simp
    nlinarith only [hz]
  have hl : x^2 - 2*c*x - c^2 ≠ 0 := by
    intro hz
    apply hns
    refine ⟨(x-c)/c, ?_⟩
    field_simp
    nlinarith only [hz]
  obtain ⟨up, low⟩ := doubled_pair_roots h hy
  rw [← up, ← low]
  exact ⟨sq_pos_of_ne_zero (div_ne_zero hl (by positivity)),
    sq_pos_of_ne_zero (div_ne_zero (by positivity : x^2+c^2 ≠ 0) (by positivity)),
    sq_pos_of_ne_zero (div_ne_zero hu (by positivity))⟩

def board (lo mid hi c : ℚ) : Fin 3 → Fin 3 → ℚ :=
  ![![lo, hi+c, mid-c], ![hi-c, mid, lo+c], ![mid+c, lo-c, hi]]

theorem board_seven_sums (lo mid hi c : ℚ) :
    (∀ i, ∑ j, board lo mid hi c i j = lo+mid+hi) ∧
    (∀ j, ∑ i, board lo mid hi c i j = lo+mid+hi) ∧
    board lo mid hi c 0 0 + board lo mid hi c 1 1 + board lo mid hi c 2 2 = lo+mid+hi := by
  refine ⟨?_, ?_, by simp [board]⟩
  · intro i
    fin_cases i <;> simp [board, Fin.sum_univ_three] <;> ring
  · intro j
    fin_cases j <;> simp [board, Fin.sum_univ_three] <;> ring

theorem board_last_diagonal_iff (lo mid hi c : ℚ) :
    board lo mid hi c 0 2 + board lo mid hi c 1 1 + board lo mid hi c 2 0 =
      lo+mid+hi ↔ lo+hi = 2*mid := by
  change mid-c + mid + (mid+c) = lo+mid+hi ↔ lo+hi = 2*mid
  constructor <;> intro h <;> linarith

theorem board_of_doubles {c x₀ y₀ x₁ y₁ x₂ y₂ : ℚ} (hc : c ≠ 0)
    (h₀ : OnCurve c x₀ y₀) (h₁ : OnCurve c x₁ y₁) (h₂ : OnCurve c x₂ y₂)
    (n₀ : y₀ ≠ 0) (n₁ : y₁ ≠ 0) (n₂ : y₂ ≠ 0) :
    ∀ i j, let z := board (doubledX c x₀ y₀) (doubledX c x₁ y₁) (doubledX c x₂ y₂) c i j
      0 < z ∧ IsSquare z := by
  have pair {x y : ℚ} (h : OnCurve c x y) (hy : y ≠ 0) :
      (0 < doubledX c x y - c ∧ IsSquare (doubledX c x y - c)) ∧
      (0 < doubledX c x y ∧ IsSquare (doubledX c x y)) ∧
      (0 < doubledX c x y + c ∧ IsSquare (doubledX c x y + c)) := by
    obtain ⟨lp, mp, up⟩ := doubled_pair_positive h hc hy
    obtain ⟨hu, hl⟩ := doubled_pair_roots h hy
    exact ⟨⟨lp, ⟨lowerRoot c x y, by simpa [pow_two] using hl.symm⟩⟩,
      ⟨mp, ⟨centerRoot c x y, by simp [doubledX, pow_two]⟩⟩,
      ⟨up, ⟨upperRoot c x y, by simpa [pow_two] using hu.symm⟩⟩⟩
  obtain ⟨l₀, m₀, u₀⟩ := pair h₀ n₀
  obtain ⟨l₁, m₁, u₁⟩ := pair h₁ n₁
  obtain ⟨l₂, m₂, u₂⟩ := pair h₂ n₂
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [board] <;>
    first | exact l₀ | exact m₀ | exact u₀ | exact l₁ | exact m₁ | exact u₁ |
      exact l₂ | exact m₂ | exact u₂

/-- Every value collision in Bremner's board is exactly one of eight
linear degeneracies when the three doubled abscissae form a progression. -/
theorem board_distinct_iff (a b c : ℚ) :
    (board (a-b) a (a+b) c).Injective2 ↔
      b ≠ 0 ∧ c ≠ 0 ∧ b ≠ c ∧ b ≠ -c ∧ b ≠ 2*c ∧ b ≠ -2*c ∧
        2*b ≠ c ∧ 2*b ≠ -c := by
  constructor
  · intro h
    have distinct (i j k l : Fin 3) (hne : i ≠ k ∨ j ≠ l) :
        board (a-b) a (a+b) c i j ≠ board (a-b) a (a+b) c k l := by
      intro he
      exact hne.elim (fun hne => hne (h he).1) (fun hne => hne (h he).2)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro he; exact distinct 0 0 1 1 (by decide) (by simp [board, he])
    · intro he; exact distinct 0 2 1 1 (by decide) (by simp [board, he])
    · intro he; exact distinct 0 0 0 2 (by decide) (by simp [board, he])
    · intro he; exact distinct 0 0 2 0 (by decide) (by simp [board, he])
    · intro he; exact distinct 1 2 0 2 (by decide) (by simp [board]; linarith)
    · intro he; exact distinct 2 1 2 0 (by decide) (by simp [board]; linarith)
    · intro he; exact distinct 1 0 0 0 (by decide) (by simp [board]; linarith)
    · intro he; exact distinct 0 1 0 0 (by decide) (by simp [board]; linarith)
  · rintro ⟨hb, hc, hbc, hbnc, hb₂, hbn₂, h₂b, h₂bn⟩ i k j l he
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> simp [board] at he ⊢
    all_goals first
      | exact hb (by linarith only [he])
      | exact hc (by linarith only [he])
      | exact hbc (by linarith only [he])
      | exact hbnc (by linarith only [he])
      | exact hb₂ (by linarith only [he])
      | exact hbn₂ (by linarith only [he])
      | exact h₂b (by linarith only [he])
      | exact h₂bn (by linarith only [he])

#print axioms tangent_doubled_x
#print axioms doubled_pair_roots
#print axioms board_seven_sums
#print axioms board_last_diagonal_iff
#print axioms board_of_doubles
#print axioms board_distinct_iff

end MagicSquares.Witness.Elliptic
