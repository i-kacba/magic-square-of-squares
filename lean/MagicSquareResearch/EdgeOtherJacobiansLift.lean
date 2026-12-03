import MagicSquareResearch.EdgeOtherJacobiansLocal

/-! Arithmetic form of the two relative square tests on the 01 quotient. -/

namespace MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians

open EdgeGenusTwo

private theorem traced_square {D a b r s n : ℚ}
    (ha : a = r^2+D*s^2) (hb : b = 2*r*s) (hN : a^2-D*b^2 = n^2) :
    IsSquare (2*a+2*n) ∨ IsSquare (2*a-2*n) := by
  have hh : (r^2-D*s^2)^2 = n^2 := by
    rw [ha,hb] at hN
    linear_combination hN
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with h | h
  · left
    apply (isSquare_iff_exists_sq _).mpr
    exact ⟨2*r, by linear_combination 2*ha-2*h⟩
  · right
    apply (isSquare_iff_exists_sq _).mpr
    exact ⟨2*r, by linear_combination 2*ha-2*h⟩

theorem norm_identities (X : ℚ) :
    (21-20*X)^2-105*(2*(1-X))^2 = 21-20*X^2 ∧
    ((80-77*X)/3)^2-385*(4*(1-X)/3)^2 = (80-77*X^2)/3 := by
  constructor <;> ring

/-- An arithmetic statement of the relative squares in Q(sqrt(105)) and
Q(sqrt(385)). The two rational coordinates record a square root in each field. -/
def RelativeSquares01 (X : ℚ) : Prop :=
  (∃ r s : ℚ, 21-20*X = r^2+105*s^2 ∧ 2*(1-X) = 2*r*s) ∧
  (∃ r s : ℚ, (80-77*X)/3 = r^2+385*s^2 ∧ 4*(1-X)/3 = 2*r*s)

theorem fourth_norms01 {R S U : ℚ} (h : CoupledQuartics R S U) :
    let X := quotientX (models 0) (roots R S U)
    21-20*X^2 = (U/S)^4 ∧ (80-77*X^2)/3 = (2/S)^4 := by
  have hS : S ≠ 0 := by
    intro hz
    have eq := h.1
    rw [hz] at eq
    nlinarith [sq_nonneg (R^2)]
  have e₁ := h.1
  have e₂ := h.2
  change 21-20*((R/(S/2))^2)^2 = (U/S)^4 ∧
    (80-77*((R/(S/2))^2)^2)/3 = (2/S)^4
  have hx : ((R/(S/2))^2)^2 = 16*R^4/S^4 := by
    field_simp [hS]
    ring
  have ho₁ : 21*S^4-320*R^4 = U^4 := by
    linear_combination (-21/5 : ℚ)*e₁+(1/5 : ℚ)*e₂
  have ho₂ : 80*S^4-1232*R^4 = 48 := by
    linear_combination -16*e₁
  rw [hx]
  constructor
  · calc
      _ = (21*S^4-320*R^4)/S^4 := by field_simp [hS]; ring
      _ = _ := by rw [ho₁,div_pow]
  · calc
      _ = (80*S^4-1232*R^4)/(3*S^4) := by field_simp [hS]; ring
      _ = _ := by rw [ho₂,div_pow]; ring

/-- On the exact coupled cover, the monic Richelot evaluations agree
with the collision squareclasses [1155] and [-5]. -/
theorem collision_kummer_pair01 {R S U : ℚ} (h : CoupledQuartics R S U) :
    let X := quotientX (models 0) (roots R S U)
    let Z := 4620*X
    IsSquare (Z/1155) ∧ IsSquare ((Z^2-22411620)/(-5)) := by
  dsimp only
  constructor
  · apply (isSquare_iff_exists_sq _).mpr
    change ∃ w : ℚ, 4620*(R/(S/2))^2/1155 = w^2
    exact ⟨2*(R/(S/2)),by ring⟩
  · apply (isSquare_iff_exists_sq _).mpr
    refine ⟨462*(U/S)^2, ?_⟩
    linear_combination 213444*(fourth_norms01 h).1

theorem rational_trace_tests01 {R S U : ℚ} (h : CoupledQuartics R S U)
    (hr : RelativeSquares01 (quotientX (models 0) (roots R S U))) :
    let X := quotientX (models 0) (roots R S U)
    (IsSquare (2*(21-20*X)+2*(U/S)^2) ∨ IsSquare (2*(21-20*X)-2*(U/S)^2)) ∧
    (IsSquare (2*((80-77*X)/3)+2*(2/S)^2) ∨ IsSquare (2*((80-77*X)/3)-2*(2/S)^2)) := by
  let X := quotientX (models 0) (roots R S U)
  obtain ⟨⟨r,s,ha,hb⟩,⟨v,w,hc,hd⟩⟩ := hr
  have ⟨hn₁,hn₂⟩ := fourth_norms01 h
  have ⟨e₁,e₂⟩ := norm_identities X
  constructor
  · apply traced_square ha hb
    change (21-20*X)^2-105*(2*(1-X))^2 = ((U/S)^2)^2
    rw [e₁, hn₁]
    ring
  · apply traced_square hc hd
    change ((80-77*X)/3)^2-385*(4*(1-X)/3)^2 = ((2/S)^2)^2
    rw [e₂, hn₂]
    ring

#print axioms norm_identities
#print axioms fourth_norms01
#print axioms collision_kummer_pair01
#print axioms rational_trace_tests01

end MagicSquares.Witness.EdgeSieve.EdgeOtherJacobians
