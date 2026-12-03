import MagicSquareResearch.EFESaturatedCertificateGrid
import MagicSquareResearch.EFECoordinate
import MagicSquareResearch.EFEExceptionalFrame
import MagicSquareResearch.ThreePrimePhysicalNamed

/-! Transport of the two signed determinant exclusions to the four named EFE layouts. -/
namespace ThreePrimeResidual.EFERunge

open MagicSquareCenter FullPrime EFEFullPrime EFEExceptional

def matrixName : EFEExceptional.Matrix → String
  | .first => "I2:0000/0011/01*0"
  | .second => "I2:0000/0011/010*"
  | .third => "I2:0000/0101/00*1"
  | .fourth => "I2:0000/0101/01*0"

theorem matrix_words (m : EFEExceptional.Matrix) (a b c : G) :
    Audit.namedWord (matrixName m) a b c = EFEExceptional.column m a b c := by
  funext j
  cases m <;> fin_cases j <;> rfl

theorem primitive_grid_of_frames {e p q r : ℕ} (he : e=p^2*q*r)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) {x y : ℤ}
    (prim : Primitive (grid ((e:ℤ)^2) x y)) (sq : ∀ i j, PositiveSquare (grid ((e:ℤ)^2) x y i j))
    {a b c : G} (na : normZ a=p) (nb : normZ b=q) (nc : normZ c=r)
    (ac : p%2=1 → r%2=1 → ∀ (d s t v : Bool),
      EFECoordinate.determinant (if d then .C else .A) a c s t v≠0)
    (bd : p%2=1 → r%2=1 → ∀ (d s t v : Bool),
      EFECoordinate.determinant (if d then .D else .B) a c s t v≠0)
    (m : EFEExceptional.Matrix) : ¬Physical.Fits (Audit.namedWord (matrixName m) a b c) x y := by
  rw [matrix_words]
  apply EFESaturatedCertificate.primitive_grid_avoids_of_layout he hp hq hr prim sq m a b c
  intro po qo ro H
  have ao : Odd (normZ a) := by rw [na,Int.odd_iff]; exact_mod_cast po
  have co : Odd (normZ c) := by rw [nc,Int.odd_iff]; exact_mod_cast ro
  have L : let w := fun j => offset (EFEFullPrime.column (fullPattern m) a b c j)
           Layout (w 0) (w 1) (w 2) (w 3) := by
    cases m <;> exact H
  obtain ⟨s,t,v,det,rest⟩ := (exact_frame hq qo (fullPattern m) nb ao co).mp L
  cases m with
  | first => exact ac po ro false s t v det
  | second => exact bd po ro false s t v det
  | third => exact ac po ro true s t v det
  | fourth => exact bd po ro true s t v det

#print axioms matrix_words
#print axioms primitive_grid_of_frames
end ThreePrimeResidual.EFERunge
