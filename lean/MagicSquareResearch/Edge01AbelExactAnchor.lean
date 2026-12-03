import MagicSquareResearch.Edge01AbelCantorTrace
import MagicSquareResearch.Edge01AbelAnchorPeriods

/-! The 43-adic chart and its periods come from the exact rational anchor. -/

namespace MagicSquares.Witness.EdgeSieve.Edge01Abel

open Polynomial Cantor Edge01SquareDisk
open scoped nonZeroDivisors
noncomputable section

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩
local notation "O" => ℤ_[43]
local notation "K" => ℚ_[43]

structure ExactAnchor43 where
  numerator : IntegralChart
  ordinary : OrdinaryChart
  branch : BranchChart
  x : O
  y : O
  z : O
  w : O
  L₀ : O
  L₁ : O
  numerator_class : chartClass numerator.exact=(483:ℕ) • chartClass seed+chartClass Cantor.branch
  split : numerator.u.map integral=(X-C x)*(X-C z)
  ordinary_v : (numerator.v.map integral).eval x=y
  branch_v : (numerator.v.map integral).eval z=w
  ordinary_curve : y^2=(curvePolynomial O).eval x
  branch_curve : w^2=(curvePolynomial O).eval z
  ordinary_x_residue : residue1849 x=1764
  ordinary_y_residue : residue1849 y=562
  branch_x_residue : residue1849 z=0
  branch_y_residue : residue1849 w=1118
  first_residue : reduce43 L₀=36
  second_residue : reduce43 L₁=14
  first_period : (L₀:K)=(period ordinary.A ((x-1:O):K)+period branch.A (w:K))/43
  second_period : (L₁:K)=(period ordinary.B ((x-1:O):K)+period branch.B (w:K))/43

def ExactAnchor43.ideal (A : ExactAnchor43) : IdealUnit :=
  chartIdeal A.numerator.exact/chartIdeal translatedSeed

theorem ExactAnchor43.class_eq (A : ExactAnchor43) :
    Additive.ofMul (ClassGroup.mk FunctionField A.ideal)=
      (482:ℕ) • Additive.ofMul (ClassGroup.mk FunctionField centerIdeal) := by
  rw [ExactAnchor43.ideal,_root_.map_div,←seed_ideal]
  change chartClass A.numerator.exact-chartClass translatedSeed=(482:ℕ) • chartClass seed
  rw [A.numerator_class,translated_seed_class]
  abel

theorem exact_anchor_exists : Nonempty ExactAnchor43 := by
  obtain ⟨P⟩ := ordinary_chart
  obtain ⟨W⟩ := branch_chart
  obtain ⟨A,deg,uMod,vMod,cl⟩ := exact_anchor_chart
  let a := A.u.coeff 0
  let b := A.u.coeff 1
  let c := A.v.coeff 0
  let d := A.v.coeff 1
  have U : A.u=quadratic a b := chart_quadratic A deg
  have V : A.v=linear c d := by
    have H := A.v_small
    rw [deg] at H
    simpa only [linear,add_comm] using
      eq_X_add_C_of_natDegree_le_one (show A.v.natDegree≤1 by omega)
  rw [U,map_quadratic] at uMod
  rw [V,map_linear] at vMod
  have ra : residue1849 (integral a)=0 := by
    have E := congrArg (fun p : M[X] => p.coeff 0) uMod
    simpa [quadratic,coeff_X_pow] using E
  have rb : residue1849 (integral b)=85 := by
    have E := congrArg (fun p : M[X] => p.coeff 1) uMod
    simpa [quadratic,coeff_X_pow] using E
  have rc : residue1849 (integral c)=1118 := by
    have E := congrArg (fun p : M[X] => p.coeff 0) vMod
    simpa [linear,coeff_C_mul] using E
  have rd : residue1849 (integral d)=1551 := by
    have E := congrArg (fun p : M[X] => p.coeff 1) vMod
    simpa [linear,coeff_C_mul] using E
  have Up : A.u.map integral=X^2+C (integral b)*X+C (integral a) := by
    rw [U,map_quadratic]
    rfl
  have Vp : A.v.map integral=C (integral d)*X+C (integral c) := by
    rw [V,map_linear,linear,add_comm]
  have valid := Polynomial.map_dvd integral A.valid
  rw [Polynomial.map_sub,Polynomial.map_pow,map_curve,Up,Vp] at valid
  obtain ⟨x,y,z,w,L₀,L₁,hy,hw,cy,cw,rx,ry,rz,rw',l₀,l₁,h₀,h₁,hx,hz⟩ :=
    normalized_anchor_of_chart P W ra rb rc rd valid
  have ne : x≠z := by
    intro e
    rw [e,rz] at rx
    exact (by decide : (0:M)≠1764) rx
  have roots : (x-z)*(x+z+integral b)=0 := by
    linear_combination hx-hz
  have bEq : integral b=-(x+z) := by
    have E := (mul_eq_zero.mp roots).resolve_left (sub_ne_zero.mpr ne)
    linear_combination E
  have aEq : integral a=x*z := by
    rw [bEq] at hx
    linear_combination hx
  have fact : A.u.map integral=(X-C x)*(X-C z) := by
    rw [Up,aEq,bEq,map_neg,map_add,map_mul]
    ring
  refine ⟨⟨A,P,W,x,y,z,w,L₀,L₁,cl,fact,?_,?_,cy,cw,rx,ry,rz,rw',l₀,l₁,h₀,h₁⟩⟩
  · rw [Vp,eval_add,eval_mul,eval_C,eval_C,eval_X,hy]
  · rw [Vp,eval_add,eval_mul,eval_C,eval_C,eval_X,hw]

def exactAnchor43 : ExactAnchor43 := Classical.choice exact_anchor_exists

theorem edge_collision_of_exact_anchor_abel {r s : ℕ} (dim : r+2+s=5)
    (hRank : 1 ≤ r) (hSha : 2 ≤ s)
    (rank_identification : Module.rank ℤ DivisorClass ≤ (r : Cardinal))
    (abel : PrincipalAbel43 exactAnchor43.ideal exactAnchor43.ordinary exactAnchor43.L₀ exactAnchor43.L₁)
    {v : ℚ} (hl : -25<v) (hu : v<25) (hs : SmoothEdge.SixSquares v) : v^2=576 :=
  edge_collision_of_principal_abel dim hRank hSha rank_identification _ _ _ _
    exactAnchor43.first_residue exactAnchor43.second_residue abel hl hu hs

#print axioms ExactAnchor43.class_eq
#print axioms exact_anchor_exists
#print axioms edge_collision_of_exact_anchor_abel

end
end MagicSquares.Witness.EdgeSieve.Edge01Abel
