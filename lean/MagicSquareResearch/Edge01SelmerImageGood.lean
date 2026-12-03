import MagicSquareResearch.Edge01SelmerRankMap
import MagicSquareResearch.MixedKummerRelativeNorm
import Mathlib.RingTheory.Valuation.Integers

/-! Local parity for the actual monic 24/25 model, including nonintegral
closed points and regularized values at all five branch roots. -/
namespace MagicSquares.Witness.EdgeSieve.Edge01SelmerImage

open Polynomial Edge01Abel
open Edge01SelmerRank (kummerBranchValue branchValue signedHead)
noncomputable section

def a {R : Type*} [CommRing R] : R := 22411620
def b {R : Type*} [CommRing R] : R := 22176000
def f {R : Type*} [CommRing R] (x : R) : R := x*(x^2-a)*(x^2-b)
def slope {R : Type*} [CommRing R] (x : R) : R := 5*x^4-3*(a+b)*x^2+a*b

theorem eval_model {R : Type*} [CommRing R] (t : R) : (monicModel R).eval t=f t := by
  simp only [monicModel,eval_mul,eval_sub,eval_pow,eval_C,eval_X]
  unfold f a b
  ring

theorem eval_derivative {R : Type*} [CommRing R] (t : R) :
    (monicModel R).derivative.eval t=slope t := by
  simp only [monicModel,derivative_mul,derivative_sub,derivative_C,derivative_pow,
    derivative_X,eval_mul,eval_add,eval_sub,eval_pow,eval_C,eval_X,eval_one,eval_zero,
    Nat.reduceSub]
  unfold slope a b
  ring

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]

def GoodValues (V : Valuation F Γ) : Prop :=
  V (2:F)=1 ∧ V (3:F)=1 ∧ V (5:F)=1 ∧ V (7:F)=1 ∧ V (11:F)=1 ∧ V (17:F)=1

private theorem unit_constants (V : Valuation F Γ) (good : GoodValues V) :
    V (a:F)=1 ∧ V (b:F)=1 ∧ V ((a:F)-b)=1 := by
  obtain ⟨p2,p3,p5,p7,p11,p17⟩ := good
  have A : (a:F)=2^2*3^3*5*7^3*11^2 := by unfold a; norm_num
  have B : (b:F)=2^8*3^2*5^3*7*11 := by unfold b; norm_num
  have C : (a:F)-b=2^2*3^2*5*7*11*17 := by unfold a b; norm_num
  refine ⟨?_,?_,?_⟩
  · simp only [A,map_mul,map_pow,p2,p3,p5,p7,p11,one_pow,mul_one]
  · simp only [B,map_mul,map_pow,p2,p3,p5,p7,p11,one_pow,mul_one]
  · rw [C]
    simp only [map_mul,map_pow,p2,p3,p5,p7,p11,p17,one_pow,mul_one]

/-- At every indicated good place all finite branch roots are integral
and their derivatives are units. -/
theorem root_good (V : Valuation F Γ) (good : GoodValues V) {t : F} (rt : f t=0) :
    V t≤1 ∧ V (slope t)=1 := by
  obtain ⟨A,B,C⟩ := unit_constants V good
  have p2 := good.1
  unfold f at rt
  rcases (mul_eq_zero.mp rt) with H|H
  · rcases (mul_eq_zero.mp H) with H|H
    · subst t
      simp only [map_zero,zero_le,slope,zero_pow (by decide : 4≠0),
        zero_pow (by decide : 2≠0),mul_zero,zero_sub,zero_add,neg_zero,true_and,map_mul,A,B,mul_one]
    · have E := sub_eq_zero.mp H
      have im : V t^2=1 := by rw [←map_pow,E,A]
      have int : V t≤1 := by
        by_contra! h
        exact (ne_of_gt (one_lt_pow₀ h (by decide : 2≠0))) im
      refine ⟨int,?_⟩
      have D : slope t=2*a*(a-b) := by
        unfold slope
        rw [show t^4=(t^2)^2 by ring,E]
        ring
      rw [D,map_mul,map_mul,p2,A,C,mul_one,mul_one]
  · have E := sub_eq_zero.mp H
    have im : V t^2=1 := by rw [←map_pow,E,B]
    have int : V t≤1 := by
      by_contra! h
      exact (ne_of_gt (one_lt_pow₀ h (by decide : 2≠0))) im
    refine ⟨int,?_⟩
    have D : slope t= -(2*b*(a-b)) := by
      unfold slope
      rw [show t^4=(t^2)^2 by ring,E]
      ring
    rw [D,Valuation.map_neg,map_mul,map_mul,p2,B,C,mul_one,mul_one]

private def shiftTail {R : Type*} [CommRing R] (t h : R) : R :=
  h^3+5*t*h^2+(10*t^2-(a+b))*h+(10*t^3-3*(a+b)*t)

private theorem shifted (t h : F) : f (t+h)=f t+h*(slope t+h*shiftTail t h) := by
  unfold f slope shiftTail
  ring

private theorem close_to_branch (V : Valuation F Γ) {x y t : F}
    (eqn : y^2=f x) (rt : f t=0) (int : V t≤1) (simple : V (slope t)=1)
    (close : V (x-t)<1) : IsSquare (V (x-t)) := by
  let h := x-t
  let ti : V.integer := ⟨t,int⟩
  let hi : V.integer := ⟨h,close.le⟩
  have bd : V (shiftTail t h)≤1 := (shiftTail ti hi).property
  have lt : V (h*shiftTail t h)<1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_right bd (V h)) close
  have u : V (slope t+h*shiftTail t h)=1 :=
    (V.map_add_eq_of_lt_left (lt.trans_eq simple.symm)).trans simple
  have E := shifted t h
  rw [rt,zero_add,show t+h=x by dsimp [h]; ring,←eqn] at E
  have H := congrArg V E
  rw [map_pow,map_mul,u,mul_one] at H
  exact (isSquare_iff_exists_sq _).mpr ⟨V y,H.symm⟩

private def reciprocalTail {R : Type*} [CommRing R] (z : R) : R :=
  -(a+b)*z+a*b*z^3

private theorem at_infinity (V : Valuation F Γ) {x y : F}
    (eqn : y^2=f x) (large : 1<V x) : IsSquare (V x) := by
  have xn : x≠0 := by intro hx; simp [hx] at large
  let z := x⁻¹
  have sm : V z<1 := (V.val_le_one_or_val_inv_lt_one x).resolve_left large.not_ge
  let zi : V.integer := ⟨z,sm.le⟩
  have bd : V (reciprocalTail z)≤1 := (reciprocalTail zi).property
  have tail : V (z*reciprocalTail z)<1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_right bd (V z)) sm
  have E : (y/x^3)^2=z*(1+z*reciprocalTail z) := by
    dsimp [z,reciprocalTail]
    unfold f at eqn
    field_simp [xn]
    linear_combination eqn
  have H := congrArg V E
  rw [map_pow,map_mul,V.map_one_add_of_lt tail,mul_one] at H
  have I := congrArg (fun u : Γ => u⁻¹) H
  change _ = (V x⁻¹)⁻¹ at I
  rw [V.map_inv,inv_inv,←inv_pow] at I
  exact (isSquare_iff_exists_sq _).mpr ⟨_,I.symm⟩

/-- At an odd good place, the unregularized shift has even valuation
even on closed points of arbitrary degree. -/
theorem shift_square (V : Valuation F Γ) (good : GoodValues V) {x y t : F}
    (eqn : y^2=f x) (rt : f t=0) : IsSquare (V (x-t)) := by
  obtain ⟨int,simple⟩ := root_good V good rt
  by_cases large : 1<V x
  · rw [V.map_sub_eq_of_lt_left (lt_of_le_of_lt int large)]
    exact at_infinity V eqn large
  have bd := V.map_sub_le (le_of_not_gt large) int
  rcases bd.lt_or_eq with close|unit
  · exact close_to_branch V eqn rt int simple close
  · rw [unit]
    exact ⟨1,by simp⟩

theorem derivative_unit (V : Valuation F Γ) (good : GoodValues V) {t : F}
    (rt : (monicModel F).eval t=0) : V ((monicModel F).derivative.eval t)=1 := by
  rw [eval_derivative]
  exact (root_good V good (by rwa [eval_model] at rt)).2

#print axioms eval_model
#print axioms derivative_unit
#print axioms shift_square
end
end MagicSquares.Witness.EdgeSieve.Edge01SelmerImage

