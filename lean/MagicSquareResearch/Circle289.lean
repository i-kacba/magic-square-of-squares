import MagicSquareResearch.CircleFiberTests

/-! The fixed (161,240,289) fiber and its rational collision point. -/
namespace MagicSquareCircle289
open MagicSquareCoupled

theorem boundary :
    (161:ℤ)^2+240^2=289^2 ∧
    (1-(240:ℚ)/289)=(7/17:ℚ)^2 ∧
    (1+(240:ℚ)/289)=(23/17:ℚ)^2 ∧
    corners ((161:ℚ)/289*0) ∧ corners ((240:ℚ)/289*1) := by
  refine ⟨by norm_num,by norm_num,by norm_num,?_,?_⟩
  · norm_num [corners]
  · exact ⟨⟨7/17,by norm_num⟩,⟨23/17,by norm_num⟩⟩

theorem lift_289 {z w : ℚ} (circ : z^2+w^2=1) :
    (corners (161*z/289) ∧ corners (240*w/289)) ↔
      ∃ r s : ℚ, 0<r ∧ 0<s ∧
        r^2=83521-25921*z^2 ∧ s^2=25921+57600*z^2 ∧
        IsSquare (2*(1+r/289)) ∧ IsSquare (2*(1+s/289)) := by
  have pz : 0<1-(161*z/289)^2 := by nlinarith [sq_nonneg w]
  have pw : 0<1-(240*w/289)^2 := by nlinarith [sq_nonneg z]
  convert MagicSquareCircleFiber.fiber_tests (a:=161) (b:=240) (h:=289) (by norm_num)
    (by norm_num) circ ⟨pz,pw⟩ using 1
  norm_num

#print axioms boundary
#print axioms lift_289
end MagicSquareCircle289
