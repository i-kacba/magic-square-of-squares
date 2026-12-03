import MagicSquareResearch.EFERungeBDExplicit

namespace ThreePrimeResidual.EFERungeAC
open FullPrime EFEFullPrime EFEPhaseTorus EFEPhaseFibers EFERungeBD

inductive Factor where | none | plus | minus

def boundary : Bool → Bool → Bool → Bool → Factor
 | false, false, false, false => .plus
 | false, false, false, true => .none
 | false, false, true, false => .minus
 | false, false, true, true => .none
 | false, true, false, false => .none
 | false, true, false, true => .minus
 | false, true, true, false => .none
 | false, true, true, true => .plus
 | true, false, false, false => .none
 | true, false, false, true => .minus
 | true, false, true, false => .none
 | true, false, true, true => .plus
 | true, true, false, false => .none
 | true, true, false, true => .minus
 | true, true, true, false => .none
 | true, true, true, true => .plus

def curve : Bool → Bool → Bool → Bool → Terms
 | false, false, false, false => [(0,0,1), (0,2,1), (1,1,-2), (2,2,2), (3,1,-1), (3,3,-2), (4,0,2), (4,2,1), (5,1,-2), (6,2,2), (7,1,-1), (7,3,-1)]
 | false, false, false, true => [(0,0,-1), (0,2,-1), (1,1,-1), (1,3,1), (3,1,1), (4,0,2), (4,4,-2), (5,3,-1), (7,1,-1), (7,3,1), (8,2,1), (8,4,1)]
 | false, false, true, false => [(0,0,-1), (0,2,-1), (1,1,-2), (2,2,-2), (3,1,-1), (3,3,-2), (4,0,-2), (4,2,-1), (5,1,-2), (6,2,-2), (7,1,-1), (7,3,-1)]
 | false, false, true, true => [(0,0,-1), (0,2,-1), (1,1,1), (1,3,-1), (3,1,-1), (4,0,2), (4,4,-2), (5,3,1), (7,1,1), (7,3,-1), (8,2,1), (8,4,1)]
 | false, true, false, false => [(0,0,1), (0,2,-1), (1,1,-1), (1,3,-1), (3,1,-1), (4,0,-2), (4,4,2), (5,3,1), (7,1,1), (7,3,1), (8,2,1), (8,4,-1)]
 | false, true, false, true => [(0,0,1), (0,2,-1), (1,1,2), (2,2,2), (3,1,-1), (3,3,2), (4,0,2), (4,2,-1), (5,1,2), (6,2,2), (7,1,-1), (7,3,1)]
 | false, true, true, false => [(0,0,1), (0,2,-1), (1,1,1), (1,3,1), (3,1,1), (4,0,-2), (4,4,2), (5,3,-1), (7,1,-1), (7,3,-1), (8,2,1), (8,4,-1)]
 | false, true, true, true => [(0,0,-1), (0,2,1), (1,1,2), (2,2,-2), (3,1,-1), (3,3,2), (4,0,-2), (4,2,1), (5,1,2), (6,2,-2), (7,1,-1), (7,3,1)]
 | true, false, false, false => [(0,0,2), (0,2,1), (1,1,-1), (1,3,-1), (3,1,-1), (4,0,-1), (4,4,1), (5,3,1), (7,1,1), (7,3,1), (8,2,-1), (8,4,-2)]
 | true, false, false, true => [(0,0,-2), (0,2,1), (1,1,-1), (2,2,-1), (3,1,1), (3,3,-1), (4,0,-1), (4,2,1), (5,1,-1), (6,2,-1), (7,1,1), (7,3,-2)]
 | true, false, true, false => [(0,0,2), (0,2,1), (1,1,1), (1,3,1), (3,1,1), (4,0,-1), (4,4,1), (5,3,-1), (7,1,-1), (7,3,-1), (8,2,-1), (8,4,-2)]
 | true, false, true, true => [(0,0,2), (0,2,-1), (1,1,-1), (2,2,1), (3,1,1), (3,3,-1), (4,0,1), (4,2,-1), (5,1,-1), (6,2,1), (7,1,1), (7,3,-2)]
 | true, true, false, false => [(0,0,-2), (0,2,1), (1,1,1), (1,3,-1), (3,1,-1), (4,0,1), (4,4,-1), (5,3,1), (7,1,1), (7,3,-1), (8,2,-1), (8,4,2)]
 | true, true, false, true => [(0,0,2), (0,2,1), (1,1,1), (2,2,1), (3,1,1), (3,3,1), (4,0,1), (4,2,1), (5,1,1), (6,2,1), (7,1,1), (7,3,2)]
 | true, true, true, false => [(0,0,-2), (0,2,1), (1,1,-1), (1,3,1), (3,1,1), (4,0,1), (4,4,-1), (5,3,-1), (7,1,-1), (7,3,1), (8,2,-1), (8,4,2)]
 | true, true, true, true => [(0,0,-2), (0,2,-1), (1,1,1), (2,2,-1), (3,1,1), (3,3,1), (4,0,-1), (4,2,-1), (5,1,1), (6,2,-1), (7,1,1), (7,3,2)]

def small : Bool → Bool → Bool → Bool → Terms
 | false, false, false, false => [(-4,-1,2), (-4,1,2), (-3,0,-4), (-2,-1,4), (-2,1,8), (-1,0,-6), (0,-1,5), (0,1,5), (1,0,-6), (2,-1,8), (2,1,4), (3,0,-4), (4,-1,2), (4,1,2)]
 | false, false, false, true => [(-4,-1,-2), (-4,1,-2), (-3,0,-4), (-2,-1,-4), (-2,1,-8), (-1,0,-2), (0,-1,3), (0,1,-3), (1,0,2), (2,-1,8), (2,1,4), (3,0,4), (4,-1,2), (4,1,2)]
 | false, false, true, false => [(-4,-1,-2), (-4,1,-2), (-3,0,-4), (-2,-1,-4), (-2,1,-8), (-1,0,-6), (0,-1,-5), (0,1,-5), (1,0,-6), (2,-1,-8), (2,1,-4), (3,0,-4), (4,-1,-2), (4,1,-2)]
 | false, false, true, true => [(-4,-1,2), (-4,1,2), (-3,0,-4), (-2,-1,4), (-2,1,8), (-1,0,-2), (0,-1,-3), (0,1,3), (1,0,2), (2,-1,-8), (2,1,-4), (3,0,4), (4,-1,-2), (4,1,-2)]
 | false, true, false, false => [(-4,-1,2), (-4,1,-2), (-3,0,-4), (-2,-1,-4), (-2,1,8), (-1,0,2), (0,-1,-3), (0,1,-3), (1,0,2), (2,-1,8), (2,1,-4), (3,0,-4), (4,-1,-2), (4,1,2)]
 | false, true, false, true => [(-4,-1,-2), (-4,1,2), (-3,0,-4), (-2,-1,4), (-2,1,-8), (-1,0,6), (0,-1,-5), (0,1,5), (1,0,-6), (2,-1,8), (2,1,-4), (3,0,4), (4,-1,-2), (4,1,2)]
 | false, true, true, false => [(-4,-1,-2), (-4,1,2), (-3,0,-4), (-2,-1,4), (-2,1,-8), (-1,0,2), (0,-1,3), (0,1,3), (1,0,2), (2,-1,-8), (2,1,4), (3,0,-4), (4,-1,2), (4,1,-2)]
 | false, true, true, true => [(-4,-1,2), (-4,1,-2), (-3,0,-4), (-2,-1,-4), (-2,1,8), (-1,0,6), (0,-1,5), (0,1,-5), (1,0,-6), (2,-1,-8), (2,1,4), (3,0,4), (4,-1,2), (4,1,-2)]
 | true, false, false, false => [(-2,-1,-2), (-2,1,-1), (-1,0,-1), (1,0,1), (2,-1,1), (2,1,2)]
 | true, false, false, true => [(-2,-1,2), (-2,1,-1), (-1,0,1), (1,0,-1), (2,-1,1), (2,1,-2)]
 | true, false, true, false => [(-2,-1,2), (-2,1,1), (-1,0,-1), (1,0,1), (2,-1,-1), (2,1,-2)]
 | true, false, true, true => [(-2,-1,-2), (-2,1,1), (-1,0,1), (1,0,-1), (2,-1,-1), (2,1,2)]
 | true, true, false, false => [(-2,-1,2), (-2,1,-1), (-1,0,1), (1,0,1), (2,-1,-1), (2,1,2)]
 | true, true, false, true => [(-2,-1,-2), (-2,1,-1), (-1,0,-1), (1,0,-1), (2,-1,-1), (2,1,-2)]
 | true, true, true, false => [(-2,-1,-2), (-2,1,1), (-1,0,1), (1,0,1), (2,-1,1), (2,1,-2)]
 | true, true, true, true => [(-2,-1,2), (-2,1,1), (-1,0,-1), (1,0,-1), (2,-1,1), (2,1,2)]

def correction : Bool → Bool → Bool → Bool → Chart → Terms
 | false, false, false, false, .xPositive => [(-4,-1,-2), (-2,-1,-4), (-1,0,-4)]
 | false, false, false, false, .xNegative => [(-6,-3,4), (-5,-2,4), (-3,-2,2)]
 | false, false, false, false, .yPositive => [(-4,-1,-2), (-2,-1,-4), (0,-1,-1)]
 | false, false, false, false, .yNegative => [(-7,-2,1), (-5,-2,4), (-3,-2,2)]
 | false, false, false, true, .xPositive => [(-4,-1,-2), (-3,0,-2), (-2,-1,-4), (-2,1,-2), (-1,2,-2)]
 | false, false, false, true, .xNegative => [(-7,-6,-2), (-6,-5,-2), (-6,-3,-4), (-5,-4,-2), (-4,-3,-2)]
 | false, false, false, true, .yPositive => [(-4,-1,-2), (-2,-1,-4), (0,-1,-1)]
 | false, false, false, true, .yNegative => [(-8,-3,-1), (-6,-3,-4), (-4,-3,-2)]
 | false, false, true, false, .xPositive => [(-4,-1,-2), (-2,-1,-4), (-1,0,4)]
 | false, false, true, false, .xNegative => [(-6,-3,4), (-5,-2,-4), (-3,-2,-2)]
 | false, false, true, false, .yPositive => [(-4,-1,-2), (-2,-1,-4), (0,-1,-1)]
 | false, false, true, false, .yNegative => [(-7,-2,-1), (-5,-2,-4), (-3,-2,-2)]
 | false, false, true, true, .xPositive => [(-4,-1,2), (-3,0,-2), (-2,-1,4), (-2,1,2), (-1,2,-2)]
 | false, false, true, true, .xNegative => [(-7,-6,-2), (-6,-5,2), (-6,-3,4), (-5,-4,-2), (-4,-3,2)]
 | false, false, true, true, .yPositive => [(-4,-1,2), (-2,-1,4), (0,-1,1)]
 | false, false, true, true, .yNegative => [(-8,-3,1), (-6,-3,4), (-4,-3,2)]
 | false, true, false, false, .xPositive => [(-4,-1,-2), (-3,0,2), (-2,-1,4), (-2,1,-2), (-1,2,2)]
 | false, true, false, false, .xNegative => [(-7,-6,-2), (-6,-5,2), (-6,-3,-4), (-5,-4,-2), (-4,-3,2)]
 | false, true, false, false, .yPositive => [(-4,-1,-2), (-2,-1,4), (0,-1,-1)]
 | false, true, false, false, .yNegative => [(-8,-3,1), (-6,-3,-4), (-4,-3,2)]
 | false, true, false, true, .xPositive => [(-4,-1,2), (-2,-1,-4), (-1,0,4)]
 | false, true, false, true, .xNegative => [(-6,-3,-4), (-5,-2,4), (-3,-2,-2)]
 | false, true, false, true, .yPositive => [(-4,-1,2), (-2,-1,-4), (0,-1,1)]
 | false, true, false, true, .yNegative => [(-7,-2,-1), (-5,-2,4), (-3,-2,-2)]
 | false, true, true, false, .xPositive => [(-4,-1,2), (-3,0,2), (-2,-1,-4), (-2,1,2), (-1,2,2)]
 | false, true, true, false, .xNegative => [(-7,-6,-2), (-6,-5,-2), (-6,-3,4), (-5,-4,-2), (-4,-3,-2)]
 | false, true, true, false, .yPositive => [(-4,-1,2), (-2,-1,-4), (0,-1,1)]
 | false, true, true, false, .yNegative => [(-8,-3,-1), (-6,-3,4), (-4,-3,-2)]
 | false, true, true, true, .xPositive => [(-4,-1,2), (-2,-1,-4), (-1,0,-4)]
 | false, true, true, true, .xNegative => [(-6,-3,-4), (-5,-2,-4), (-3,-2,2)]
 | false, true, true, true, .yPositive => [(-4,-1,2), (-2,-1,-4), (0,-1,1)]
 | false, true, true, true, .yNegative => [(-7,-2,1), (-5,-2,-4), (-3,-2,2)]
 | true, false, false, false, .xPositive => [(-2,-1,1), (-1,0,1)]
 | true, false, false, false, .xNegative => [(-7,-4,1), (-6,-3,1)]
 | true, false, false, false, .yPositive => [(-2,-1,1)]
 | true, false, false, false, .yNegative => [(-6,-3,1)]
 | true, false, false, true, .xPositive => [(-2,-1,1)]
 | true, false, false, true, .xNegative => [(-5,-2,-1)]
 | true, false, false, true, .yPositive => [(-2,-1,1)]
 | true, false, false, true, .yNegative => [(-5,-2,-1)]
 | true, false, true, false, .xPositive => [(-2,-1,-1), (-1,0,1)]
 | true, false, true, false, .xNegative => [(-7,-4,1), (-6,-3,-1)]
 | true, false, true, false, .yPositive => [(-2,-1,-1)]
 | true, false, true, false, .yNegative => [(-6,-3,-1)]
 | true, false, true, true, .xPositive => [(-2,-1,1)]
 | true, false, true, true, .xNegative => [(-5,-2,1)]
 | true, false, true, true, .yPositive => [(-2,-1,1)]
 | true, false, true, true, .yNegative => [(-5,-2,1)]
 | true, true, false, false, .xPositive => [(-2,-1,1), (-1,0,1)]
 | true, true, false, false, .xNegative => [(-7,-4,-1), (-6,-3,-1)]
 | true, true, false, false, .yPositive => [(-2,-1,1)]
 | true, true, false, false, .yNegative => [(-6,-3,-1)]
 | true, true, false, true, .xPositive => [(-2,-1,1)]
 | true, true, false, true, .xNegative => [(-5,-2,1)]
 | true, true, false, true, .yPositive => [(-2,-1,1)]
 | true, true, false, true, .yNegative => [(-5,-2,1)]
 | true, true, true, false, .xPositive => [(-2,-1,-1), (-1,0,1)]
 | true, true, true, false, .xNegative => [(-7,-4,-1), (-6,-3,1)]
 | true, true, true, false, .yPositive => [(-2,-1,-1)]
 | true, true, true, false, .yNegative => [(-6,-3,1)]
 | true, true, true, true, .xPositive => [(-2,-1,1)]
 | true, true, true, true, .xNegative => [(-5,-2,-1)]
 | true, true, true, true, .yPositive => [(-2,-1,1)]
 | true, true, true, true, .yNegative => [(-5,-2,-1)]

def limit : Bool → Bool → Bool → Bool → ℕ
 | false, false, false, false => 62
 | false, false, false, true => 50
 | false, false, true, false => 62
 | false, false, true, true => 50
 | false, true, false, false => 50
 | false, true, false, true => 62
 | false, true, true, false => 50
 | false, true, true, true => 62
 | true, false, false, false => 8
 | true, false, false, true => 8
 | true, false, true, false => 8
 | true, false, true, true => 8
 | true, true, false, false => 8
 | true, true, false, true => 8
 | true, true, true, false => 8
 | true, true, true, true => 8

def removed {K : Type*} [Field K] (x y : K) : Factor → K
 | .none => 1
 | .plus => x*y+1
 | .minus => x*y-1

def rawEquation {K : Type*} [Field K] (d s t v : Bool) (x y : K) : K :=
  if d then
    ((x^4*y^2) + signed s (x^0*y^0) - signed t (x^3*y^1))*((x^0*y^0) - signed s (x^4*y^2) - signed v (x^4*y^0)) - ((x^0*y^0) + signed s (x^4*y^2) - signed t (x^1*y^1))*((x^4*y^2) - signed s (x^0*y^0) - signed v (x^0*y^2))
  else
    ((x^4*y^2) + signed s (x^4*y^0) - signed t (x^1*y^1))*((x^0*y^0) - signed s (x^0*y^2) - signed v (x^4*y^2)) - ((x^0*y^0) + signed s (x^0*y^2) - signed t (x^3*y^1))*((x^4*y^2) - signed s (x^4*y^0) - signed v (x^0*y^0))

theorem raw_eq {K : Type*} [Field K] (d s t v : Bool) (x y : K) :
    equation (if d then .C else .A) x y s t v = rawEquation d s t v x y := by
  cases d <;> rfl

set_option maxHeartbeats 1500000 in
theorem factorization {K : Type*} [Field K] (d s t v : Bool) (x y : K) :
    equation (if d then .C else .A) x y s t v =
        removed x y (boundary d s t v) * eval x y (curve d s t v) := by
  rw [raw_eq]
  cases d <;> cases s <;> cases t <;> cases v <;>
    norm_num [rawEquation,signed,removed,boundary,eval,termEval,curve] <;> ring

def charts (d s t v : Bool) (j : Chart) : Terms :=
  normalize (small d s t v ++ multiply (curve d s t v) (correction d s t v j))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem support (d s t v : Bool) (j : Chart) : ∀ m ∈ charts d s t v j, allowed j m := by
  cases d <;> cases s <;> cases t <;> cases v <;> cases j <;> decide +kernel

theorem mass_exact (d s t v : Bool) : mass (small d s t v) = limit d s t v := by
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

#print axioms factorization
#print axioms support
#print axioms mass_exact
end ThreePrimeResidual.EFERungeAC
