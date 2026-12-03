import MagicSquareResearch.EFERungeBDExplicit
import MagicSquareResearch.EFERungeBDPhysical

/-! Sparse exact face values of the determinant and the Runge function. -/
namespace ThreePrimeResidual.EFERungeBD

open FullPrime EFEFullPrime EFEPhaseFibers

def zeroTerms : EFERunge.Form → EFERunge.Form
  | [] => []
  | a :: as => if a.2.1 = 0 then a :: zeroTerms as else zeroTerms as

theorem eval_zeroTerms {R : Type*} [CommRing R] (P : EFERunge.Form) (u v : R) :
    EFERunge.evaluate (zeroTerms P) 0 u v = EFERunge.evaluate P 0 u v := by
  induction P with
  | nil => rfl
  | cons a as ih =>
      by_cases h : a.2.1 = 0
      · rw [zeroTerms, if_pos h]
        change _ + EFERunge.evaluate (zeroTerms as) 0 u v = _ + EFERunge.evaluate as 0 u v
        rw [ih]
      · rw [zeroTerms, if_neg h, ih]
        change EFERunge.evaluate as 0 u v =
          (a.1 : R)*0^a.2.1*u^a.2.2.1*v^a.2.2.2 + EFERunge.evaluate as 0 u v
        simp [h]

private theorem eval_perm {R : Type*} [CommRing R] {P Q : EFERunge.Form} (h : P.Perm Q)
    (x u v : R) : EFERunge.evaluate P x u v = EFERunge.evaluate Q x u v :=
  (h.map _).sum_eq

def xFace (d : Bool) (s t v : ℤ) : EFERunge.Form :=
  if d then
    let a := 16*(2-v)
    let M := a*(s*v+2)
    [(2*a,0,0,1), (M+8*(2-v)+s*v+2*(2-v)*s,0,1,0),
      (s*v*a+1+4*(2-v)*v,0,3,0), (2*(2-v)*s,0,5,0)]
  else
    let M := -3*t*(4*s+1)
    [(M+6*t,0,1,0), (M-8*t,0,0,1), (16*t*v,0,0,0), (-22*s*t*v,0,0,2),
      (8*s*t,0,0,3), (6*t*v,0,0,4)]

def yFace (d : Bool) (s t v : ℤ) : EFERunge.Form :=
  if d then
    let a := 16*(2-v)
    [(8*(2-v)*t*v,0,0,3), (s*t*(4-v),0,0,1), (t*(a+3*s*v),0,1,0),
      (24*(2-v)*t*v-a*s*t,0,3,0), (-4*t*v,0,5,0), (-2*a*s*t*v,0,7,0)]
  else
    [(6*t*v,0,0,4), (8*s*v,0,0,3), (8*s*t*v,0,0,2), (13*v,0,0,1), (22*v,0,1,0),
      (20*s*t*v,0,2,0), (-4*s*v,0,3,0), (-3*t*v-6*s*t*v,0,4,0), (-8*v,0,5,0),
      (4*t*v,0,6,0), (3*s*v,0,7,0)]

def xEdge (d : Bool) (s v : ℤ) : EFERunge.Form :=
  if d then [(2*s,0,2,0),(v,0,0,0)] else [(s*v,0,3,0),(v,0,1,0)]

def yEdge (d : Bool) (s t v : ℤ) : EFERunge.Form :=
  if d then [(v,0,0,0),(s*v,0,4,0)] else [(-t,0,1,0),(2*s,0,4,0)]

set_option maxRecDepth 8192 in
theorem evaluate_xFace {R : Type*} [CommRing R] (d s t v : Bool) (u ui : R) :
    EFERunge.evaluate (convert .xPositive
      (presentation d (signed s 1) (signed t 1) (signed v 1) .xPositive)) 0 u ui =
    EFERunge.evaluate (xFace d (signed s 1) (signed t 1) (signed v 1)) 0 u ui := by
  rw [← eval_zeroTerms]
  apply eval_perm
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

set_option maxRecDepth 8192 in
theorem evaluate_yFace {R : Type*} [CommRing R] (d s t v : Bool) (u ui : R) :
    EFERunge.evaluate (convert .yPositive
      (presentation d (signed s 1) (signed t 1) (signed v 1) .yPositive)) 0 u ui =
    EFERunge.evaluate (yFace d (signed s 1) (signed t 1) (signed v 1)) 0 u ui := by
  rw [← eval_zeroTerms]
  apply eval_perm
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

theorem evaluate_xEdge {R : Type*} [CommRing R] (d s t v : Bool) (u ui : R) :
    EFERunge.evaluate (convert .xPositive
      (determinant d (signed s 1) (signed t 1) (signed v 1))) 0 u ui =
    EFERunge.evaluate (xEdge d (signed s 1) (signed v 1)) 0 u ui := by
  rw [← eval_zeroTerms]
  apply eval_perm
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

theorem evaluate_yEdge {R : Type*} [CommRing R] (d s t v : Bool) (u ui : R) :
    EFERunge.evaluate (convert .yPositive
      (determinant d (signed s 1) (signed t 1) (signed v 1))) 0 u ui =
    EFERunge.evaluate (yEdge d (signed s 1) (signed t 1) (signed v 1)) 0 u ui := by
  rw [← eval_zeroTerms]
  apply eval_perm
  cases d <;> cases s <;> cases t <;> cases v <;> decide +kernel

#print axioms evaluate_xFace
#print axioms evaluate_yFace
#print axioms evaluate_xEdge
#print axioms evaluate_yEdge

end ThreePrimeResidual.EFERungeBD
