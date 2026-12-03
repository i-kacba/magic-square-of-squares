import MagicSquareResearch.MixedKummerAddition
import MagicSquareResearch.MixedCantorLogArithmetic
import MagicSquareResearch.MixedQuarticOrderUnits

/-! Exact representatives of the torsion class and the tested Mumford class. -/

namespace MagicSquareCenter.MixedKummerAddition

open Polynomial MixedQuarticOrder MixedKummerReal
open MixedDyadicDivisors (SquareClasses squareClass class_remove_square)

noncomputable section

theorem theta_ne_zero : theta≠0 := by
  intro E
  have H := theta_relation
  simp [quartic,E] at H

theorem eta_ne_zero : (eta:K)≠0 := by
  intro E
  exact units_named.2.2.ne_zero (NumberField.RingOfIntegers.coe_injective (by simpa using E))

theorem branch_value : beta MixedCantorLog.branch.u= -theta := by
  simp [MixedCantorLog.branch,mumfordValue_eq_aeval]

theorem seed_polynomial : MixedCantorLog.seed.u=X^2-C 6*X+1 := by
  simp [MixedCantorLog.seed,MixedCantorLog.quad,MixedCantorLog.poly]
  ring

def seedRoot : K := (9*theta^3-149*theta^2+1231*theta+29)/32

/-- The coefficient identity verifies the square witness in the exact quartic field. -/
theorem seed_value : beta MixedCantorLog.seed.u=(eta:K)*seedRoot^2 := by
  have degree : (X^2-C 6*X+1:ℚ[X]).natDegree=2 := by compute_degree!
  change mumfordValue MixedCantorLog.seed.u=_
  rw [seed_polynomial,mumfordValue_eq_aeval,degree,eta_formula]
  simp only [Even.neg_pow (by decide : Even 2),one_pow,one_mul,map_add,map_sub,map_mul,
    map_pow,map_one,aeval_X,map_ofNat]
  unfold seedRoot
  have cert (t : K) :
      65536*(t^2-6*t+1)-(5*t^3-81*t^2+659*t+409)*(9*t^3-149*t^2+1231*t+29)^2 =
        quartic t*(-405*t^5+13491*t^4-225530*t^3+1883022*t^2-7874577*t-278433) := by
    unfold quartic
    ring
  have E := cert theta
  rw [theta_relation,zero_mul] at E
  field_simp
  linear_combination E

theorem seedRoot_ne_zero : seedRoot≠0 := by
  intro E
  have H := beta_ne_zero MixedCantorLog.seed_valid.1
    (MixedCantorLog.seed_valid.2.2.1.trans_lt (by decide : 2<4))
  rw [seed_value,E] at H
  exact H (by simp)

theorem branch_value_ne_zero : beta MixedCantorLog.branch.u≠0 := by
  rw [branch_value]
  exact neg_ne_zero.mpr theta_ne_zero

theorem seed_value_ne_zero : beta MixedCantorLog.seed.u≠0 := by
  rw [seed_value]
  exact mul_ne_zero eta_ne_zero (pow_ne_zero 2 seedRoot_ne_zero)

theorem branch_class :
    betaClass MixedCantorLog.branch.u branch_value_ne_zero =
      squareClass (-theta) (neg_ne_zero.mpr theta_ne_zero) := by
  unfold betaClass
  congr 1
  exact branch_value

theorem seed_class :
    betaClass MixedCantorLog.seed.u seed_value_ne_zero=squareClass (eta:K) eta_ne_zero :=
  class_remove_square eta_ne_zero seedRoot_ne_zero seed_value_ne_zero seed_value

/-- The named unit classes remain independent in the fraction field.
If their product is a field square, its root is integral because its
square is integral. -/
theorem named_unit_mask_square_field {a b c : Fin 2} {x : K}
    (H : (-1:K)^a.val*theta^b.val*(eta:K)^c.val=x^2) :
    a.val=0∧b.val=0∧c.val=0 := by
  let z : O := (-1:O)^a.val*thetaInt^b.val*eta^c.val
  have E : (z:K)=x^2 := by simpa [z] using H
  have I : IsIntegral ℤ (x^2) := E ▸ z.property
  let w : O := ⟨x,IsIntegral.of_pow (by decide : 0<2) I⟩
  have Q : z=w^2 := by
    apply NumberField.RingOfIntegers.coe_injective (K:=K)
    change algebraMap O K z=algebraMap O K (w^2)
    rw [map_pow]
    exact E
  exact named_unit_mask_square Q

/-- The two specific classes and their product are all nontrivial. -/
theorem seed_and_branch_independent :
    squareClass (-theta) (neg_ne_zero.mpr theta_ne_zero)≠1 ∧
    squareClass (eta:K) eta_ne_zero≠1 ∧
    squareClass (-theta) (neg_ne_zero.mpr theta_ne_zero)*squareClass (eta:K) eta_ne_zero≠1 := by
  refine ⟨?_,?_,?_⟩
  · intro E
    obtain ⟨x,hx⟩ := (class_eq_one_iff _).mp E
    have H := named_unit_mask_square_field (a:=1) (b:=1) (c:=0) (by simpa using hx.symm)
    exact (by decide : (1:Fin 2).val≠0) H.1
  · intro E
    obtain ⟨x,hx⟩ := (class_eq_one_iff _).mp E
    have H := named_unit_mask_square_field (a:=0) (b:=0) (c:=1) (by simpa using hx.symm)
    exact (by decide : (1:Fin 2).val≠0) H.2.2
  · intro E
    rw [←class_mul (neg_ne_zero.mpr theta_ne_zero) eta_ne_zero] at E
    obtain ⟨x,hx⟩ := (class_eq_one_iff _).mp E
    have H := named_unit_mask_square_field (a:=1) (b:=1) (c:=1) (by simpa using hx.symm)
    exact (by decide : (1:Fin 2).val≠0) H.1

#print axioms branch_class
#print axioms seed_class
#print axioms named_unit_mask_square_field
#print axioms seed_and_branch_independent

end
end MagicSquareCenter.MixedKummerAddition
