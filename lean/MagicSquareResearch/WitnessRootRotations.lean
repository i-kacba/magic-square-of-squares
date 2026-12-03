
import Mathlib

/-! Common quaternion rotations of the roots of a square grid. -/

namespace MagicSquares.Witness.RootRotations

abbrev Grid (K : Type*) := Fin 3 → Fin 3 → K

def qnorm {K : Type*} [CommRing K] (w x y z : K) : K :=
  w^2 + x^2 + y^2 + z^2

def numerator {K : Type*} [CommRing K] (w x y z : K) : Matrix (Fin 3) (Fin 3) K :=
  ![![w^2+x^2-y^2-z^2, 2*(x*y-w*z), 2*(x*z+w*y)],
    ![2*(x*y+w*z), w^2-x^2+y^2-z^2, 2*(y*z-w*x)],
    ![2*(x*z-w*y), 2*(y*z+w*x), w^2-x^2-y^2+z^2]]

def rotate {K : Type*} [CommRing K] (A : Grid K) (w x y z : K) : Grid K :=
  fun i j =>
    A i 0 * numerator w x y z 0 j +
    A i 1 * numerator w x y z 1 j +
    A i 2 * numerator w x y z 2 j

def normSq {K : Type*} [CommRing K] (u : Fin 3 → K) : K :=
  u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2

def column {K : Type*} [CommRing K] (B : Grid K) (j : Fin 3) : K :=
  normSq fun i => B i j

def diagonal {K : Type*} [CommRing K] (B : Grid K) : K :=
  B 0 0 ^ 2 + B 1 1 ^ 2 + B 2 2 ^ 2

def antidiagonal {K : Type*} [CommRing K] (B : Grid K) : K :=
  B 0 2 ^ 2 + B 1 1 ^ 2 + B 2 0 ^ 2

theorem row_norm {K : Type*} [CommRing K] (A : Grid K) (w x y z : K) (i : Fin 3) :
    normSq (rotate A w x y z i) = normSq (A i) * qnorm w x y z ^ 2 := by
  simp [normSq, rotate, numerator, qnorm]
  ring

theorem numerator_det {K : Type*} [CommRing K] (w x y z : K) :
    Matrix.det (numerator w x y z) = qnorm w x y z ^ 3 := by
  rw [Matrix.det_fin_three]
  simp [numerator, qnorm]
  ring

theorem four_tests_iff (A : Grid ℚ) (w x y z S : ℚ)
    (h : ∀ i, normSq (A i) = S) :
    let B := rotate A w x y z
    let L := S * qnorm w x y z ^ 2
    (column B 0 = column B 1 ∧ column B 1 = column B 2 ∧
      diagonal B = L ∧ antidiagonal B = L) ↔
    ((∀ i, normSq (B i) = L) ∧ (∀ j, column B j = L) ∧
      diagonal B = L ∧ antidiagonal B = L) := by
  let B := rotate A w x y z
  let L := S * qnorm w x y z ^ 2
  have hr (i : Fin 3) : normSq (B i) = L := by
    change normSq (rotate A w x y z i) = L
    rw [row_norm, h]
  have htotal : column B 0 + column B 1 + column B 2 = 3 * L := by
    simp only [column, normSq]
    have h₀ := hr 0
    have h₁ := hr 1
    have h₂ := hr 2
    simp only [normSq] at h₀ h₁ h₂
    linear_combination h₀ + h₁ + h₂
  change (column B 0 = column B 1 ∧ column B 1 = column B 2 ∧
      diagonal B = L ∧ antidiagonal B = L) ↔
    ((∀ i, normSq (B i) = L) ∧ (∀ j, column B j = L) ∧
      diagonal B = L ∧ antidiagonal B = L)
  constructor
  · rintro ⟨h₁, h₂, hd, ha⟩
    refine ⟨hr, ?_, hd, ha⟩
    intro j
    fin_cases j
    · change column B 0 = L
      linarith only [h₁, h₂, htotal]
    · change column B 1 = L
      linarith only [h₁, h₂, htotal]
    · change column B 2 = L
      linarith only [h₁, h₂, htotal]
  · rintro ⟨_, hc, hd, ha⟩
    exact ⟨(hc 0).trans (hc 1).symm, (hc 1).trans (hc 2).symm, hd, ha⟩

def elliptic {K : Type*} [CommRing K] : Grid K :=
  ![![2319826, 5079619, 1131359], ![3879709, 2579761, 3279754], ![3468481, 79994, 4519661]]

def rankThree {K : Type*} [CommRing K] : Grid K :=
  ![![584595, 885082, 263151], ![361174, 629055, 817443], ![849807, 123651, 675950]]

def sevenLines (A : Grid ℤ) (S : ℤ) : Prop :=
  (∀ i, normSq (A i) = S ∧ column A i = S) ∧ diagonal A = S

theorem elliptic_control :
    sevenLines (rotate elliptic 1 0 0 0) 32464095042318 ∧
    antidiagonal (rotate elliptic 1 0 0 0) = (19965500451363 : ℤ) := by
  unfold sevenLines
  decide +kernel

theorem rankThree_control :
    sevenLines (rotate rankThree 1 0 0 0) 1194369909550 ∧
    antidiagonal (rotate rankThree 1 0 0 0) = (1187130579075 : ℤ) := by
  unfold sevenLines
  decide +kernel

/-- The middle row, middle column and two diagonals count the centre four
times. All other entries occur once. -/
theorem center_from_lines (B : Grid ℚ) (L : ℚ)
    (hr : ∀ i, normSq (B i) = L) (hc : column B 1 = L)
    (hd : diagonal B = L) (ha : antidiagonal B = L) :
    3 * B 1 1 ^ 2 = L := by
  have h₀ := hr 0
  have h₂ := hr 2
  simp only [normSq, column, diagonal, antidiagonal] at h₀ h₂ hc hd ha
  linear_combination hc + hd + ha - h₀ - h₂

def RotationTests (A : Grid ℚ) (w x y z S : ℚ) : Prop :=
  let B := rotate A w x y z
  column B 0 = column B 1 ∧ column B 1 = column B 2 ∧
    diagonal B = S * qnorm w x y z ^ 2 ∧ antidiagonal B = S * qnorm w x y z ^ 2

theorem rotation_requires_square (A : Grid ℚ) (w x y z S : ℚ)
    (hrow : ∀ i, normSq (A i) = S) (hn : qnorm w x y z ≠ 0)
    (ht : RotationTests A w x y z S) : IsSquare (S / 3) := by
  obtain ⟨hr, hc, hd, ha⟩ := (four_tests_iff A w x y z S hrow).mp ht
  have he := center_from_lines _ _ hr (hc 1) hd ha
  refine (isSquare_iff_exists_sq _).mpr ⟨rotate A w x y z 1 1 / qnorm w x y z, ?_⟩
  rw [div_pow]
  apply (div_eq_div_iff (by norm_num) (pow_ne_zero 2 hn)).2
  linear_combination -he

def withSigns {K : Type*} [CommRing K] (A : Grid K) (negative : Fin 3 → Fin 3 → Bool) : Grid K :=
  fun i j => if negative i j then -A i j else A i j

theorem signed_row_norm {K : Type*} [CommRing K] (A : Grid K)
    (negative : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    normSq (withSigns A negative i) = normSq (A i) := by
  have h (j : Fin 3) : withSigns A negative i j ^ 2 = A i j ^ 2 := by
    unfold withSigns
    split <;> simp
  simp only [normSq, h]

private theorem elliptic_rows (i : Fin 3) : normSq ((elliptic : Grid ℚ) i) = 32464095042318 := by
  fin_cases i <;> decide +kernel

private theorem rankThree_rows (i : Fin 3) : normSq ((rankThree : Grid ℚ) i) = 1194369909550 := by
  fin_cases i <;> decide +kernel

theorem elliptic_center_nonsquare : ¬ IsSquare ((32464095042318 : ℚ) / 3) := by
  decide +kernel

theorem rankThree_center_nonsquare : ¬ IsSquare ((1194369909550 : ℚ) / 3) := by
  decide +kernel

theorem elliptic_no_rotation (negative : Fin 3 → Fin 3 → Bool) (w x y z : ℚ)
    (hn : qnorm w x y z ≠ 0) :
    ¬ RotationTests (withSigns elliptic negative) w x y z 32464095042318 := by
  intro ht
  apply elliptic_center_nonsquare
  refine rotation_requires_square _ _ _ _ _ _ ?_ hn ht
  intro i
  rw [signed_row_norm, elliptic_rows]

theorem rankThree_no_rotation (negative : Fin 3 → Fin 3 → Bool) (w x y z : ℚ)
    (hn : qnorm w x y z ≠ 0) :
    ¬ RotationTests (withSigns rankThree negative) w x y z 1194369909550 := by
  intro ht
  apply rankThree_center_nonsquare
  refine rotation_requires_square _ _ _ _ _ _ ?_ hn ht
  intro i
  rw [signed_row_norm, rankThree_rows]

#print axioms center_from_lines
#print axioms rotation_requires_square
#print axioms elliptic_no_rotation
#print axioms rankThree_no_rotation
#print axioms row_norm
#print axioms numerator_det
#print axioms four_tests_iff
#print axioms elliptic_control
#print axioms rankThree_control

end MagicSquares.Witness.RootRotations
