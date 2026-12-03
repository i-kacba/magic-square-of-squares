import MagicSquareResearch.MixedAbelKernel
import MagicSquareResearch.MixedAbelRelationDisk
import MagicSquareResearch.MixedMordellWeilFinite

/-! Explicit anchor periods in the principal-divisor criterion. -/
namespace MagicSquareCenter.MixedAbelRelation
open MixedCantorLog MixedCantorGeometry MixedAbelKernel MixedChabautyDisk
open scoped PowerSeries
noncomputable section
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "O" => ℤ_[7]
local notation "K" => ℚ_[7]

def anchorIntegral (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    (j : ℕ) : K :=
  let S := seriesAt (seedCenter P)
  primitive (coefficients (ordForm S j)) ((Q.xOrd-P.xOrd : O):K) +
    primitive (coefficients (branchForm S j)) (((Q.d*Q.xBranch+Q.c)-(P.d*P.xBranch+P.c) : O):K)

theorem anchor_units (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7) :
    IsUnit (endpointCoordinates P Q).1 ∧ IsUnit (endpointCoordinates P Q).2 := by
  have E := endpoint_residue P Q
  change (residue7 (endpointCoordinates P Q).1, residue7 (endpointCoordinates P Q).2)=(1,6) at E
  exact ⟨unit_of_residue (by rw [Prod.mk.inj E |>.1]; decide),
    unit_of_residue (by rw [Prod.mk.inj E |>.2]; decide)⟩

/-- Reciprocity of the computed periods on the principal relations implies disk uniqueness. -/
theorem disk_uniqueness_of_reciprocity
    (periods : ∀ (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
      (z : Bool) (a b : O) (t W : O⟦X⟧), differential z a b t W →
      ∀ (x w : ℚ) (h : w^2=x*MixedPairHalf.D x), inDisk z x →
      ∀ (m n : ℤ) (f : (FractionRing Affine)ˣ),
      anchor^n*toPrincipalIdeal Affine (FractionRing Affine) f=(diskDivisor h z)^m →
      (m:K)*primitive (coefficients W) (parameter z x w)=
        (n:K)*((a:K)*anchorIntegral P Q 0+(b:K)*anchorIntegral P Q 1)) :
    MixedGenusTwo.DiskUniqueness := by
  let _ := MixedMordellWeil.moduleFinite_affinePicard
  obtain ⟨P⟩ := seed_pair
  obtain ⟨Q⟩ := eleven_pair
  obtain ⟨u,v⟩ := anchor_units P Q
  apply disk_uniqueness_of_principal_periods (endpointCoordinates P Q) u v
  intro z a b t W d x w h hx m n f E
  rw [periods P Q z a b t W d x w h hx m n f E]
  have e := endpoint_primitive P Q
  change (7*((endpointCoordinates P Q).1:K),7*((endpointCoordinates P Q).2:K))=
    (anchorIntegral P Q 0,anchorIntegral P Q 1) at e
  rw [←(Prod.mk.inj e).1,←(Prod.mk.inj e).2,PadicInt.coe_add,PadicInt.coe_mul,PadicInt.coe_mul]
  ring

#print axioms anchor_units
#print axioms disk_uniqueness_of_reciprocity
end
end MagicSquareCenter.MixedAbelRelation
