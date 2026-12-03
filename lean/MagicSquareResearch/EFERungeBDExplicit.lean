import MagicSquareResearch.EFERungeBDLaurent

/-! Four integral Laurent representatives for each signed B and D phase curve. -/
namespace ThreePrimeResidual.EFERungeBD

open FullPrime EFEFullPrime EFEPhaseTorus EFEPhaseFibers

def half (d : Bool) (s t v : ℤ) : Terms :=
  if d then
    let a := 16*(2-v)
    [(-4,-1,a*v), (-4,1,2*s*a), (-3,0,-8*(2-v)*t*v), (-2,-1,4*s), (-2,1,4),
     (-1,0,-t*(a+s*v)), (0,-1,a*(s*v+2))]
  else
    [(-3,-1,6), (-3,1,6*s), (-2,-1,8*s*t), (-2,0,12*s*t*v), (-2,1,8*t),
     (-1,-1,-4*s), (-1,0,16*v), (-1,1,-16), (0,-1,-3*t*(4*s+1))]

def functionTerms (d : Bool) (s t v : ℤ) : Terms :=
  half d s t v ++ reflect (half d s t v)

def quotientX (d : Bool) (s t v : ℤ) : Terms :=
  if d then
    let a := 16*(2-v)
    [(-4,-1,a), (-3,0,8*(2-v)*t), (-2,-1,2*s+2*(2-v)*s*v),
     (-2,1,4*(2-v)), (-1,0,s*t+2*(2-v)*s*t*v), (-1,2,2*(2-v)*t)]
  else
    [(-3,-2,6*v), (-2,-2,8*s*t*v), (-2,-3,6*t),
     (-1,-2,-16*s*v), (-1,-3,8*s), (-1,-4,6*v)]

def quotientY (d : Bool) (s t v : ℤ) : Terms :=
  if d then
    let a := 16*(2-v)
    [(-4,-1,a), (-2,-1,4*s*v), (0,-1,2*v*a)]
  else
    [(-4,-1,-6*t), (-3,-1,-8*s), (-2,-1,4*s*t), (-1,-1,3)]

def quotient (d : Bool) (s t v : ℤ) : Chart → Terms
  | .xPositive => neg (quotientX d s t v)
  | .xNegative => shift (-8) (-4) (reflect (quotientX d s t v))
  | .yPositive => neg (quotientY d s t v)
  | .yNegative => shift (-8) (-4) (reflect (quotientY d s t v))

def presentation (d : Bool) (s t v : ℤ) (side : Chart) : Terms :=
  normalize (functionTerms d s t v ++ multiply (determinant d s t v) (quotient d s t v side))

set_option maxRecDepth 8192 in
theorem presentation_support (d s t v : Bool) (side : Chart) :
    ∀ m ∈ presentation d (signed s 1) (signed t 1) (signed v 1) side, allowed side m := by
  cases d <;> cases s <;> cases t <;> cases v <;> cases side <;> decide +kernel

theorem evaluation {K : Type*} [Field K] (d s t v : Bool) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : equation (if d then .D else .B) x y s t v = 0) (side : Chart) :
    eval x y (presentation d (signed s 1) (signed t 1) (signed v 1) side) =
      eval x y (functionTerms d (signed s 1) (signed t 1) (signed v 1)) := by
  simp [presentation, eval_normalize, eval_multiply x y hx hy, eval_determinant, h]

theorem mass_bound (d s t v : Bool) :
    mass (functionTerms d (signed s 1) (signed t 1) (signed v 1)) ≤
      (if d then 738 else 182) := by
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

theorem physical_evaluation (d s t v : Bool) {a c : G} (ha : a ≠ 0) (hc : c ≠ 0)
    (h : EFECoordinate.determinant (if d then .D else .B) a c s t v = 0) (side : Chart) :
    eval (phase a) (phase c) (presentation d (signed s 1) (signed t 1) (signed v 1) side) =
      eval (phase a) (phase c) (functionTerms d (signed s 1) (signed t 1) (signed v 1)) := by
  have nz {z : G} (hz : z ≠ 0) : phase z ≠ 0 := by
    exact div_ne_zero (emb_ne (pow_ne_zero _ hz)) (emb_ne (pow_ne_zero _ (by simpa using hz)))
  exact evaluation d s t v (nz ha) (nz hc) (equation_of_det _ ha hc s t v h) side

#print axioms presentation_support
#print axioms physical_evaluation
#print axioms mass_bound

end ThreePrimeResidual.EFERungeBD
