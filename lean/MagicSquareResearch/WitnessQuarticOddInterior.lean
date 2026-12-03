import MagicSquareResearch.WitnessCubedTwoFree

namespace MagicSquareCenter.Witness.QuarticOddInterior

/-- An interior edge has zero offset modulo the interior prime.
If the three remaining offsets have a common scale and are signed fourth powers,
then 2 or -2 is a fourth power in the residue field. -/
theorem signed_fourth_of_zero_edge {F : Type*} [Field F]
    (a b edge k x y : F) (hx : x ≠ 0) (hk : k ≠ 0)
    (ha : a = k*x^4 ∨ a = -k*x^4)
    (he : (a+b=0 ∧ edge=a-b) ∨ (a-b=0 ∧ edge=a+b))
    (hother : edge = k*y^4 ∨ edge = -k*y^4) :
    ∃ t : F, t^4=2 ∨ t^4= -2 := by
  have double : edge = 2*a := by
    rcases he with ⟨hz,rfl⟩|⟨hz,rfl⟩ <;> linear_combination -hz
  rw [double] at hother
  refine ⟨y/x, ?_⟩
  rw [div_pow]
  rcases ha with ha|ha <;> rcases hother with hb|hb <;> rw [ha] at hb
  · left
    apply (div_eq_iff (pow_ne_zero _ hx)).2
    apply mul_left_cancel₀ hk
    linear_combination -hb
  · right
    apply (div_eq_iff (pow_ne_zero _ hx)).2
    apply mul_left_cancel₀ hk
    linear_combination hb
  · right
    apply (div_eq_iff (pow_ne_zero _ hx)).2
    apply mul_left_cancel₀ hk
    linear_combination -hb
  · left
    apply (div_eq_iff (pow_ne_zero _ hx)).2
    apply mul_left_cancel₀ hk
    linear_combination hb

#print axioms signed_fourth_of_zero_edge

end MagicSquareCenter.Witness.QuarticOddInterior

