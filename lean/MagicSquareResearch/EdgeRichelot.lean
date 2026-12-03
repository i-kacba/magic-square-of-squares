import MagicSquareResearch.EdgeGenusTwoNineteen
import Mathlib.GroupTheory.Index

/-! Arithmetic certificates for the two Richelot Kummer images of model 03. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeRichelot

open EdgeGenusTwo

private def a : ℚ := 66759
private def b : ℚ := 6349959
private def dualA : ℚ := -4*a
private def dualB : ℚ := -4*b

private def monic (a b z : ℚ) : ℚ := z*(z^2+a)*(z^2+b)

theorem rational_points :
    (80 : ℚ)^2 = quintic (models 2) 1 ∧
    ((1080 : ℚ)/49)^2 = quintic (models 2) (3/7) ∧
    (137078480 : ℚ)^2 = monic a b 1309 ∧
    (37766520 : ℚ)^2 = monic a b 561 ∧
    ((3105 : ℚ)/196)^2 =
      2*(27/14)*(77*(27/14)^2-3)*(17*(27/14)^2-63) ∧
    (108578745 : ℚ)^2 = monic dualA dualB 5049 := by
  decide +kernel

/-- The coefficient determinant and derivative brackets of the splitting
`(Z, Z² + a, Z² + b)`, with coefficients ordered by increasing degree. -/
theorem richelot_coefficients (z : ℚ) :
    -(a*1-b*1) = 6283200 ∧
    (2*z)*(z^2+b)-(z^2+a)*(2*z) = 2*(b-a)*z ∧
    (2*z)*z-(z^2+b) = z^2-b ∧
    (z^2+a)-z*(2*z) = a-z^2 := by
  constructor
  · decide +kernel
  · constructor
    · ring
    · constructor <;> ring

/-- Divide the bracket product by the determinant and substitute
`(-z/2, w/4)` for the coordinates on the bracket curve. -/
theorem dual_twist (z : ℚ) :
    4^2 * (2*(b-a)*(-z/2)*((-z/2)^2-b)*(a-(-z/2)^2)/(b-a)) =
      monic dualA dualB z := by
  norm_num [a, b, dualA, dualB, monic]
  ring

/-- The sign in the correspondence is fixed before square normalization. -/
theorem correspondence_identity (x z : ℚ) :
    x*(2*(b-a)*z) + (x^2+a)*(z^2-b) + (x^2+b)*(a-z^2) =
      -(b-a)*(x-z)^2 := by
  ring

theorem nonsplit_factors :
    ¬ IsSquare (-a) ∧ ¬ IsSquare (-b) ∧
      ¬ IsSquare (-dualA) ∧ ¬ IsSquare (-dualB) := by
  decide +kernel

theorem reduction_support :
    (66759 : ℕ) = 3*7*11*17^2 ∧
    (6349959 : ℕ) = 3^2*7^3*11^2*17 ∧
    (6283200 : ℕ) = 2^6*3*5^2*7*11*17 := by
  decide +kernel

private def originalRows : Fin 4 → ℚ × ℚ :=
  ![(231,231), (119,1), (1309,385), (561,330)]

private def dualRows : Fin 3 → ℚ × ℚ :=
  ![(-231,-231), (-119,1), (561,165)]

private def scale (c : ℚ × ℚ) (s t : ℚ) : ℚ × ℚ :=
  (c.1*s^2, c.2*t^2)

theorem original_evaluations :
    (a,a*(b-a)^2) = scale (originalRows 0) 17 (17*(b-a)) ∧
    (b,(b-a)^2) = scale (originalRows 1) 231 (b-a) ∧
    (1309,1309^2+a) = scale (originalRows 2) 1 68 ∧
    (561,561^2+a) = scale (originalRows 3) 1 34 := by
  decide +kernel

theorem dual_evaluations :
    (dualA,dualA*(dualB-dualA)^2) =
      scale (dualRows 0) 34 (34*(dualB-dualA)) ∧
    (dualB,(dualB-dualA)^2) = scale (dualRows 1) 462 (dualB-dualA) ∧
    (5049,5049^2+dualA) = scale (dualRows 2) 3 391 := by
  decide +kernel

private def squareClassWord {n : ℕ} (rows : Fin n → ℚ × ℚ)
    (mask : ℕ) (coord : ℚ × ℚ → ℚ) : ℚ :=
  (List.ofFn (fun j : Fin n => if mask.testBit j.val then coord (rows j) else 1)).prod

/-- Every nonempty subproduct has at least one nonsquare coordinate. -/
theorem independent_words :
    (∀ i : Fin 16, i ≠ 0 →
      ¬ (IsSquare (squareClassWord originalRows i.val Prod.fst) ∧
         IsSquare (squareClassWord originalRows i.val Prod.snd))) ∧
    (∀ i : Fin 8, i ≠ 0 →
      ¬ (IsSquare (squareClassWord dualRows i.val Prod.fst) ∧
         IsSquare (squareClassWord dualRows i.val Prod.snd))) := by
  decide +kernel

/-- The finite-index identity for the two directions of Richelot descent.
Here `φ.range ⊓ ψ.ker = ⊥` follows from `ψ ∘ φ = [2]` and
`ker φ = J(ℚ)[2]` in the application. -/
theorem isogeny_index {G G' : Type*} [CommGroup G] [CommGroup G']
    (φ : G →* G') (ψ : G' →* G) (h : φ.range ⊓ ψ.ker = ⊥) :
    φ.range.index * ψ.range.index = Nat.card ψ.ker * (ψ.comp φ).range.index := by
  have hr : φ.range.relIndex (φ.range ⊔ ψ.ker) = Nat.card ψ.ker := by
    rw [Subgroup.relIndex_sup_left, ← Subgroup.inf_relIndex_right, h,
      Subgroup.relIndex_bot_left]
  have hi := Subgroup.relIndex_mul_index (show φ.range ≤ φ.range ⊔ ψ.ker from le_sup_left)
  rw [hr] at hi
  rw [← MonoidHom.map_range, Subgroup.index_map, ← hi, mul_assoc]

theorem rank_at_least_three {r i j : ℕ} (hi : 16 ≤ i) (hj : 8 ≤ j)
    (h : i*j = 16*2^r) : 3 ≤ r := by
  have h₁ : 128 ≤ i*j := Nat.mul_le_mul hi hj
  by_contra! hr
  interval_cases r <;> norm_num at h <;> omega

#print axioms rational_points
#print axioms richelot_coefficients
#print axioms dual_twist
#print axioms correspondence_identity
#print axioms nonsplit_factors
#print axioms reduction_support
#print axioms original_evaluations
#print axioms dual_evaluations
#print axioms independent_words
#print axioms isogeny_index
#print axioms rank_at_least_three

end MagicSquares.Witness.EdgeSieve.EdgeRichelot
