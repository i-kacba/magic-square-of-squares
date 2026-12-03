import MagicSquareResearch.MixedCantorGeometryIdeals
import Mathlib.RingTheory.AdjoinRoot

/-! Identification of the quadratic algebra with the usual affine quotient. -/
namespace MagicSquareCenter.MixedCantorGeometry
open Polynomial MixedCantorLog
noncomputable section

def affineRelation : Polynomial ℚ[X] := X^2-C curve

private def quotientToAffine : AdjoinRoot affineRelation →ₐ[ℚ[X]] Affine :=
  AdjoinRoot.liftAlgHom affineRelation (Algebra.ofId ℚ[X] Affine) Y (by
    change ((X : Polynomial ℚ[X])^2-C curve).eval₂ base Y=0
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, pow_two, Y_mul_Y, sub_self])

private def affineToQuotient : Affine →ₐ[ℚ[X]] AdjoinRoot affineRelation :=
  QuadraticAlgebra.lift ⟨AdjoinRoot.root affineRelation, by
    have H := AdjoinRoot.eval₂_root affineRelation
    change ((X : Polynomial ℚ[X])^2-C curve).eval₂ (AdjoinRoot.of affineRelation)
      (AdjoinRoot.root affineRelation)=0 at H
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero, pow_two] at H
    simpa only [Algebra.smul_def,mul_one,AdjoinRoot.algebraMap_eq,map_zero,zero_mul,add_zero] using H⟩

private theorem quotientToAffine_Y : quotientToAffine (AdjoinRoot.root affineRelation)=Y := by
  simp only [quotientToAffine,AdjoinRoot.liftAlgHom_root]

private theorem affineToQuotient_Y : affineToQuotient Y=AdjoinRoot.root affineRelation := by
  change (0:ℚ[X]) • (1:AdjoinRoot affineRelation) +
    (1:ℚ[X]) • AdjoinRoot.root affineRelation = _
  simp

/-- AdjoinRoot is the quotient of the polynomial ring in Y by (Y²-g). -/
def quotient_equiv : AdjoinRoot affineRelation ≃ₐ[ℚ[X]] Affine :=
  AlgEquiv.ofAlgHom quotientToAffine affineToQuotient
    (by
      apply QuadraticAlgebra.algHom_ext
      change quotientToAffine (affineToQuotient Y)=Y
      rw [affineToQuotient_Y,quotientToAffine_Y])
    (by
      apply AdjoinRoot.algHom_ext
      change affineToQuotient (quotientToAffine (AdjoinRoot.root affineRelation))=AdjoinRoot.root affineRelation
      rw [quotientToAffine_Y,affineToQuotient_Y])

theorem quotient_mumford (A : Chart) :
    Ideal.map quotient_equiv.toRingHom
      (Ideal.span {algebraMap ℚ[X] (AdjoinRoot affineRelation) A.u,
        AdjoinRoot.root affineRelation-algebraMap ℚ[X] (AdjoinRoot affineRelation) A.v}) =
      mumford A := by
  rw [Ideal.map_span]
  have hY : quotient_equiv (AdjoinRoot.root affineRelation)=Y := quotientToAffine_Y
  change Ideal.span (quotient_equiv '' {algebraMap ℚ[X] (AdjoinRoot affineRelation) A.u,
    AdjoinRoot.root affineRelation-algebraMap ℚ[X] (AdjoinRoot affineRelation) A.v}) = mumford A
  simp only [Set.image_insert_eq,Set.image_singleton,AlgEquiv.commutes,map_sub,hY,mumford,base]

/-- The involution fixing X and negating Y sends a Mumford ideal to its conjugate. -/
theorem conjugation_mumford (A : Chart) :
    Ideal.map (starRingEnd Affine) (mumford A) = mumford (conjugate A) := by
  have hb (p : ℚ[X]) : star (base p) = base p := by
    ext <;> simp [base]
  have hy : star Y = -Y := by
    ext <;> simp [Y]
  have hv : star (Y-base A.v) = -(Y+base A.v) := by
    rw [star_sub,hy,hb]
    ring
  change Ideal.map (starRingEnd Affine) (Ideal.span {base A.u,Y-base A.v}) = _
  rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton,starRingEnd_apply,
    starRingEnd_apply,hb,hv,Ideal.span_pair_neg]
  simp only [mumford,conjugate,map_neg,sub_neg_eq_add]

#print axioms quotient_equiv
#print axioms conjugation_mumford
#print axioms quotient_mumford

end
end MagicSquareCenter.MixedCantorGeometry

