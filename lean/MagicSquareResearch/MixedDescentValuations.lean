import Mathlib.RingTheory.Valuation.Integers
import MagicSquareResearch.MixedGenusTwo

/-! Local support of the odd-degree descent evaluations on the mixed quintic.
The valued field may be any extension containing the point and the branch root. -/
namespace MagicSquareCenter.MixedDescentValuations

variable {F Γ : Type*} [Field F] [LinearOrderedCommGroupWithZero Γ]

def quintic {R : Type*} [CommRing R] (x : R) : R :=
  x*(x^4-16*x^3+126*x^2+80*x+1)

def slope {R : Type*} [CommRing R] (x : R) : R :=
  5*x^4-64*x^3+378*x^2+160*x+1

private def tailTerm {R : Type*} [CommRing R] (t h : R) : R :=
  h^3+(5*t-16)*h^2+(10*t^2-64*t+126)*h+(10*t^3-96*t^2+378*t+80)

private theorem shifted (t h : F) :
    quintic (t+h) = quintic t+h*(slope t+h*tailTerm t h) := by
  unfold quintic slope tailTerm
  ring

private theorem close_to_branch (v : Valuation F Γ) {x y t : F}
    (eqn : y^2=quintic x) (root : quintic t=0) (integral : v t≤1)
    (simple : v (slope t)=1) (close : v (x-t)<1) : IsSquare (v (x-t)) := by
  let h := x-t
  let ti : v.integer := ⟨t,integral⟩
  let hi : v.integer := ⟨h,close.le⟩
  have bound : v (tailTerm t h)≤1 := (tailTerm ti hi).property
  have small : v (h*tailTerm t h)<1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_right bound (v h)) close
  have unit : v (slope t+h*tailTerm t h)=1 :=
    (v.map_add_eq_of_lt_left (small.trans_eq simple.symm)).trans simple
  have E := shifted t h
  rw [root,zero_add,show t+h=x by dsimp [h]; ring,←eqn] at E
  have val := congrArg v E
  rw [map_pow,map_mul,unit,mul_one] at val
  exact (isSquare_iff_exists_sq _).mpr ⟨v y,val.symm⟩

private def reciprocalTail {R : Type*} [CommRing R] (z : R) : R :=
  -16+126*z+80*z^2+z^3

private theorem at_infinity (v : Valuation F Γ) {x y : F}
    (eqn : y^2=quintic x) (large : 1<v x) : IsSquare (v x) := by
  have xn : x≠0 := by intro hx; simp [hx] at large
  let z := x⁻¹
  have small : v z<1 := (v.val_le_one_or_val_inv_lt_one x).resolve_left large.not_ge
  let zi : v.integer := ⟨z,small.le⟩
  have bound : v (reciprocalTail z)≤1 := (reciprocalTail zi).property
  have tail : v (z*reciprocalTail z)<1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_right bound (v z)) small
  have E : (y/x^3)^2=z*(1+z*reciprocalTail z) := by
    dsimp [z,reciprocalTail]
    unfold quintic at eqn
    field_simp [xn]
    linear_combination eqn
  have val := congrArg v E
  rw [map_pow,map_mul,v.map_one_add_of_lt tail,mul_one] at val
  have E' := congrArg (fun a : Γ => a⁻¹) val
  change _ = (v x⁻¹)⁻¹ at E'
  rw [v.map_inv,inv_inv,←inv_pow] at E'
  exact (isSquare_iff_exists_sq _).mpr ⟨_,E'.symm⟩

/-- At every integral simple branch root the local value of the descent
coordinate is a square in the value group with zero. This includes
nonintegral abscissae and points over extensions of the base field. -/
theorem simple_root_value (v : Valuation F Γ) {x y t : F} (eqn : y^2=quintic x)
    (root : quintic t=0) (integral : v t≤1) (simple : v (slope t)=1) :
    IsSquare (v (x-t)) := by
  by_cases large : 1<v x
  · rw [v.map_sub_eq_of_lt_left (lt_of_le_of_lt integral large)]
    exact at_infinity v eqn large
  have bound := v.map_sub_le (le_of_not_gt large) integral
  rcases bound.lt_or_eq with close|unit
  · exact close_to_branch v eqn root integral simple close
  · rw [unit]
    exact ⟨1,by simp⟩

/-- The factor X has simple reduction at every finite place since D(0)=1. -/
theorem abscissa_value (v : Valuation F Γ) {x y : F} (eqn : y^2=quintic x) :
    IsSquare (v x) := by
  simpa only [sub_zero] using simple_root_value v eqn (t:=0) (by simp [quintic])
    (by simp) (by simp [slope])

/-- Every branch root of this monic integral equation belongs to the valuation ring. -/
theorem root_integral (v : Valuation F Γ) {t : F} (root : quintic t=0) : v t≤1 := by
  by_contra! large
  have tn : t≠0 := by intro h; simp [h] at large
  let z := t⁻¹
  have small : v z<1 := (v.val_le_one_or_val_inv_lt_one t).resolve_left large.not_ge
  let zi : v.integer := ⟨z,small.le⟩
  have bound : v (reciprocalTail z)≤1 := (reciprocalTail zi).property
  have smallTail : v (z*reciprocalTail z)<1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_right bound (v z)) small
  have E : 1+z*reciprocalTail z=0 := by
    dsimp [z,reciprocalTail]
    unfold quintic at root
    have H := (mul_eq_zero.mp root).resolve_left tn
    field_simp [tn]
    linear_combination H
  have unit := v.map_one_add_of_lt smallTail
  rw [E,map_zero] at unit
  exact zero_ne_one unit

private def globalBezout {R : Type*} [CommRing R] (x : R) : R :=
  1857625*x^4-29734325*x^3+234258239*x^2+147052349*x+909312

private theorem good_slope (v : Valuation F Γ) {t : F} (root : quintic t=0)
    (h2 : v (2:F)=1) (h3 : v (3:F)=1) (h37 : v (37:F)=1) : v (slope t)=1 := by
  let ti : v.integer := ⟨t,root_integral v root⟩
  have bs : v (globalBezout t)≤1 := (globalBezout ti).property
  have ss : v (slope t)≤1 := (slope ti).property
  have id : globalBezout t*slope t=(2:F)^13*3*37 := by
    unfold globalBezout slope quintic at *
    linear_combination -(-9288125*t^3+118949625*t^2-702972495*t-292542269)*root
  have V := congrArg v id
  simp only [map_mul,map_pow,h2,h3,h37,one_pow,mul_one] at V
  exact le_antisymm ss (V ▸ (mul_le_of_le_one_left' bs))

private def mod37B {R : Type*} [CommRing R] (x : R) : R :=
  8*x^3+6*x^2+18*x-11

private def mod37Q {R : Type*} [CommRing R] (x : R) : R :=
  -x^7+12*x^6-68*x^5-21*x^4-221*x^3+26*x^2+47*x

/-- At residue characteristic 37 only the branch at 11 can have nonunit derivative. -/
theorem simple_away_from_eleven (v : Valuation F Γ) {t : F} (root : quintic t=0)
    (h37 : v (37:F)<1) (away : ¬v (t-11)<1) : v (slope t)=1 := by
  let ti : v.integer := ⟨t,root_integral v root⟩
  have ss : v (slope t)≤1 := (slope ti).property
  apply ss.antisymm
  by_contra! small
  have id : t-11=mod37B t*slope t+37*mod37Q t := by
    unfold mod37B mod37Q slope quintic at *
    linear_combination (-3*t^2-10*t+4)*root
  apply away
  rw [id]
  apply v.map_add_lt
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (mod37B ti).property) small
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (mod37Q ti).property) h37

/-- At a Weierstrass point use the derivative squareclass, the regularized
evaluation of the function X-t. -/
def branchEvaluation (x t : F) [DecidableEq F] : F :=
  if x=t then slope t else x-t

theorem good_branch_evaluation [DecidableEq F] (v : Valuation F Γ) {x y t : F}
    (eqn : y^2=quintic x) (root : quintic t=0)
    (good : (v (2:F)=1 ∧ v (3:F)=1 ∧ v (37:F)=1) ∨ (v (37:F)<1 ∧ ¬v (t-11)<1)) :
    IsSquare (v (branchEvaluation x t)) := by
  have simple : v (slope t)=1 := by
    rcases good with ⟨h2,h3,h37⟩|⟨h37,away⟩
    · exact good_slope v root h2 h3 h37
    · exact simple_away_from_eleven v root h37 away
  unfold branchEvaluation
  split
  · rw [simple]
    exact ⟨1,by simp⟩
  · exact simple_root_value v eqn root (root_integral v root) simple

#print axioms good_branch_evaluation

#print axioms simple_root_value
#print axioms abscissa_value
end MagicSquareCenter.MixedDescentValuations
