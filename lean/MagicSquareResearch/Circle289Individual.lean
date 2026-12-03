import MagicSquareResearch.Circle289

/-! Individual square tests for the fixed 289 fiber and a split quartic covering. -/
namespace MagicSquareCircle289Individual
open MagicSquareCoupled

/-- The two sign cubics and their common even quartic, with actual ordinates. -/
theorem individual_quotients {k z w : ℚ} (circ : z^2+w^2=1) (h : corners (k*z)) :
    ∃ a b : ℚ, a^2=1+k*z ∧ b^2=1-k*z ∧
      (w*a)^2=(1-z^2)*(1+k*z) ∧ (w*b)^2=(1-z^2)*(1-k*z) ∧
      (w*a*b)^2=(1-z^2)*(1-k^2*z^2) := by
  obtain ⟨b,hb⟩ := h.1.exists_sq
  obtain ⟨a,ha⟩ := h.2.exists_sq
  refine ⟨a,b,ha.symm,hb.symm,?_,?_,?_⟩
  all_goals simp only [mul_pow,←ha,←hb,show w^2=1-z^2 by linarith]
  ring

theorem corner_parameter {w : ℚ} (hw : corners (240*w/289)) :
    ∃ t : ℚ, 60*w*(1+t^2)^2=289*t*(t^2-1) := by
  obtain ⟨a,ea⟩ := hw.2.exists_sq
  obtain ⟨b,eb⟩ := hw.1.exists_sq
  let A := |a|
  let B := |b|
  have A2 : A^2=1+240*w/289 := by simpa [A] using ea.symm
  have B2 : B^2=1-240*w/289 := by simpa [B] using eb.symm
  have AB : A^2+B^2=2 := by linarith only [A2,B2]
  have den : 0<2+A+B := by dsimp [A,B]; positivity
  let t := (B-A)/(2+A+B)
  have recA : A*(1+t^2)=1-2*t-t^2 := by
    dsimp [t]; field_simp [den.ne']; linear_combination (2*A+2)*AB
  have eq : 60*w*(1+t^2)^2=289*t*(t^2-1) := by
    linear_combination (289/4:ℚ)*((A*(1+t^2))+(1-2*t-t^2))*recA -
      (289/4:ℚ)*(1+t^2)^2*A2
  exact ⟨t,eq⟩

#print axioms individual_quotients
#print axioms corner_parameter
end MagicSquareCircle289Individual
