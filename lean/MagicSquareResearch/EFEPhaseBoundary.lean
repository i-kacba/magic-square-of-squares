import MagicSquareResearch.EFEPhaseTorus
import MagicSquareResearch.EFEBDBranchModel

/-! The two reciprocal boundary charts of the B and D phase curves. -/
namespace ThreePrimeResidual.EFEPhaseBoundary
open FullPrime EFEFullPrime EFEPhaseTorus

section
variable {R : Type*} [CommRing R]

private def term (x u y w : R) (ij : ℕ × ℕ) :=
  x^ij.1*u^(4-ij.1)*y^ij.2*w^(2-ij.2)

private def side (P : Pattern) (x u y w : R) (s t : Bool) (diff : Bool) :=
  let z := fun j => term x u y w (powers P j)
  if diff then z 0 - signed s (z 1) - signed t (z 3)
  else z 0 + signed s (z 1) - signed t (z 2)

def homogenized (P : Pattern) (x u y w : R) (s t v : Bool) :=
  side P u x w y s t false * side P x u y w s v true -
  side P x u y w s t false * side P u x w y s v true

theorem reciprocal (P : Pattern) (x u y w : R) (s t v : Bool) :
    homogenized P u x w y s t v = -homogenized P x u y w s t v := by
  unfold homogenized
  ring

theorem affine (P : Pattern) (x y : R) (s t v : Bool) :
    homogenized P x 1 y 1 s t v = equation P x y s t v := by
  have forward (j : Fin 4) : term x 1 y 1 (powers P j)=words P false x y j := by simp [term,words]
  have backward (j : Fin 4) : term 1 x 1 y (powers P j)=words P true x y j := by simp [term,words]
  simp only [homogenized,side,forward,backward,ite_false,Bool.false_eq_true,ite_true,equation]
  rfl

theorem fiber_B (y w : R) (s t v : Bool) :
    homogenized .B 0 1 y w s t v =
    signed v (y*w*(w^2+signed s (y^2))) := by
  cases s <;> cases t <;> cases v <;>
    norm_num [homogenized,side,term,powers,signed,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

theorem fiber_D (y w : R) (s t v : Bool) :
    homogenized .D 0 1 y w s t v =
    w^2*(2*signed s (y^2)+signed v (w^2)) := by
  cases s <;> cases t <;> cases v <;>
    norm_num [homogenized,side,term,powers,signed,Matrix.cons_val_two,Matrix.cons_val_three] <;> ring

/-- The order-two part at (0,infinity); nilpotence discards terms of order ≥3. -/
theorem node_jet_D (h x w : R) (hn : h^3=0) (s t v : Bool) :
    homogenized .D (h*x) 1 1 (h*w) s t v =
    h^2 * signed s (w*(2*w-signed t x)) := by
  have vanish (n : ℕ) (H : 3≤n) : h^n=0 := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le H
    rw [pow_add,hn,zero_mul]
  cases s <;> cases t <;> cases v <;>
    norm_num [homogenized,side,term,powers,signed,Matrix.cons_val_two,Matrix.cons_val_three] <;>
    ring_nf <;> simp [vanish _ (by decide : 3≤4),vanish _ (by decide : 3≤6),
      vanish _ (by decide : 3≤8),vanish _ (by decide : 3≤10)]

theorem branch_model (isD s t v : Bool) (x y : R) :
    equation (if isD then .D else .B) x y s t v =
    EFEBDBranch.clearedDet isD (signed s 1) (signed t 1) (signed v 1) x y := by
  rw [←affine]
  cases isD <;> cases s <;> cases t <;> cases v <;>
    norm_num [homogenized,side,term,powers,signed,EFEBDBranch.clearedDet,
      Matrix.cons_val_two,Matrix.cons_val_three]

end

theorem splitting_intersection (a : Fin 9) (b : Fin 5)
    (start : (a.val,b.val)≠(0,0)) (whole : (a.val,b.val)≠(8,4)) :
    4 ≤ a.val*(4-b.val)+(8-a.val)*b.val := by
  revert a b
  decide

#print axioms branch_model
#print axioms splitting_intersection
#print axioms reciprocal
#print axioms affine
#print axioms fiber_B
#print axioms fiber_D
#print axioms node_jet_D
end ThreePrimeResidual.EFEPhaseBoundary
