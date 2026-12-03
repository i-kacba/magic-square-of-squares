import MagicSquareResearch.MixedAbelMovingReciprocalCoordinates
import MagicSquareResearch.MixedAbelGlobalDiskShift

/-! The smooth affine chart at the rational moving point, after translating its reciprocal parameter. -/
namespace MagicSquareCenter.MixedAbelMovingReciprocal
open MixedAbelGlobalDisk MixedAbelDiskDivisor MixedAbelPolar MixedChabautyDisk MixedAbelKernel
open MixedAbelRelation (differential)
open MixedAbelSpecialization (modelPolynomial)
open Polynomial hiding factor
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "Q₇" => ℚ_[7]
variable {K : Type*} [Field K] [CharZero K] [Algebra Q₇ K]
local notation "T" => (PowerSeries.X : K⟦X⟧)

def movingParameter {x y : ℚ} (curve : y^2=x*MixedPairHalf.D x) (hx : 7∣x.den) : O :=
  ⟨(y:Q₇)/(x:Q₇)^3,(infinity_parameter curve hx).1.trans (by norm_num)⟩

theorem moving_small {x y : ℚ} (curve : y^2=x*MixedPairHalf.D x) (hx : 7∣x.den) :
    ‖movingParameter curve hx‖<1 := (infinity_parameter curve hx).1.trans_lt (by norm_num)

theorem moving_coordinates {x y : ℚ} (curve : y^2=x*MixedPairHalf.D x) (hx : 7∣x.den)
    (a b : O) (v W : O⟦X⟧) (form : differential false a b v W)
    (q : O) (hq : ‖q‖<1) (eq : (q:Q₇)=(y:Q₇)/(x:Q₇)^3) :
    let V := shifted (K:=K) q hq v
    let z := shifted (K:=K) q hq PowerSeries.X
    ∃ (X' Y' : K⟦X⟧) (u : K⟦X⟧ˣ), V*X'=1 ∧ Y'=z*X'^3 ∧
      X'.constantCoeff=(x:K) ∧ Y'.constantCoeff=(y:K) ∧ (y:K)≠0 ∧
      X'=PowerSeries.C (x:K)+T*(u:K⟦X⟧) ∧
      Y'^2=aeval X' (modelPolynomial K) ∧
      shifted (K:=K) q hq W*(2*Y')=(PowerSeries.C (integralMap a)+PowerSeries.C (integralMap b)*X')*
        PowerSeries.derivative K X' := by
  let S : InfinityChart := ⟨v,form.1,form.2.1⟩
  let e := shifted (K:=K) q hq
  let V := e v
  let z := e PowerSeries.X
  have E := centered_reciprocal_value S curve hx q hq eq
  rw [centeredSeries_apply,mapConstant,shift_constant] at E
  have vk : (algebraMap Q₇ K) ((x:Q₇)⁻¹)=(x:K)⁻¹ := by simp
  have vc : V.constantCoeff=(x:K)⁻¹ := (shifted_constant (K:=K) q hq v).trans
    ((congrArg (algebraMap Q₇ K) E).trans vk)
  have xc : x≠0 := by intro H; subst x; simp at hx
  have cn : (x:K)≠0 := by exact_mod_cast xc
  have qn : (q:Q₇)≠0 := eq ▸ (infinity_parameter curve hx).2
  have Q : integralMap (K:=K) q=(y:K)/(x:K)^3 := by
    change algebraMap Q₇ K (q:Q₇)=_; rw [eq]; simp
  have bn : integralMap (K:=K) q≠0 := (map_ne_zero_iff _ (algebraMap Q₇ K).injective).mpr qn
  have yn : (y:K)≠0 := by intro Y; exact bn (by simp [Q,Y])
  have Z : z=PowerSeries.C (integralMap (K:=K) q)+T := (shifted_X q hq).trans (add_comm ..)
  obtain ⟨_,H,dW⟩ := shifted_reciprocal (K:=K) q hq v W a b form.2.1 form.2.2
  change (PowerSeries.C (integralMap q)+T)^2=aeval V (infinityPolynomial K) at H
  rw [←Z] at H dW
  obtain ⟨X',u,U,C,P⟩ := affine_parameter_unit V z (x:K) _ cn bn vc Z H
  have Y : (z*X'^3).constantCoeff=(y:K) := by
    rw [map_mul,map_pow,C,Z,map_add,PowerSeries.constantCoeff_C,PowerSeries.constantCoeff_X,add_zero,Q]
    field_simp
  exact ⟨X',z*X'^3,u,U,rfl,C,Y,yn,P,affine_equation V z X' U H,affine_differential V z X' _ _ _ U dW⟩

#print axioms moving_coordinates
end
end MagicSquareCenter.MixedAbelMovingReciprocal
