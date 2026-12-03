import MagicSquareResearch.MixedAbelKernelInverse

/-! The concrete Abel coordinates of the displacement from seed to eleven. -/
namespace MagicSquareCenter.MixedAbelKernel

open MixedCantorLog MixedChabautyDisk
open scoped PowerSeries
noncomputable section

local instance primeSevenAtAbelEndpoint : Fact (Nat.Prime 7) := ⟨by decide⟩
local notation "Z₇" => ℤ_[7]
local notation "Q₇" => ℚ_[7]

private theorem residue_unit_inv (u : Z₇ˣ) :
    residue7 (↑u⁻¹ : Z₇)=(residue7 (↑u:Z₇))⁻¹ := by
  have hn := (u.isUnit.map residue7).ne_zero
  apply mul_right_cancel₀ hn
  rw [inv_mul_cancel₀ hn,←map_mul]
  simp

/-- The linear approximation to the analytic chart is exactly the first-order
term used by the logarithm certificate. -/
theorem seed_abel_residue (P : LocalPair seed 32 16 23 14) (ord branch : Z₇) :
    reduceDirection (abelCoordinates (seriesAt (seedCenter P)) (ord,branch))=
      firstOrder P ord branch := by
  let D := seedCenter P
  let S := seriesAt D
  change (residue7 (primitiveDivSeven (ordForm S 0) ord+primitiveDivSeven (branchForm S 0) branch),
    residue7 (primitiveDivSeven (ordForm S 1) ord+primitiveDivSeven (branchForm S 1) branch))=_
  have ordMod : residue7 (↑(ordUnit D).unit⁻¹:Z₇)=(residue7 (2*D.yOrd))⁻¹ := by
    rw [residue_unit_inv,(ordUnit D).unit_spec]
  have branchMod : residue7 (↑(branchUnit D).unit⁻¹:Z₇)=
      (residue7 (modelDerivative D.xBranch))⁻¹ := by
    rw [residue_unit_inv,(branchUnit D).unit_spec]
  simp only [map_add,primitiveDivSeven_residue,ordForm_const,branchForm_const,pow_zero,pow_one,
    one_mul,map_mul,ordMod,branchMod]
  change (((residue7 (2:Z₇)*residue7 (P.d*P.xOrd+P.c)))⁻¹*residue7 ord+
    (residue7 (modelDerivative P.xBranch))⁻¹*residue7 branch,
    residue7 P.xOrd*((residue7 (2:Z₇)*residue7 (P.d*P.xOrd+P.c)))⁻¹*residue7 ord+
    residue7 P.xBranch*(residue7 (modelDerivative P.xBranch))⁻¹*residue7 branch)=_
  simp only [firstOrder,map_mul]
  apply Prod.ext <;> dsimp only <;> ring

def endpointCoordinates (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7) :
    Z₇×Z₇ := mumfordAbelEquiv (seedCenter P) (elevenCenter Q).toChart

theorem endpoint_coordinates_of_changes
    (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    (ord branch : Z₇) (ho : Q.xOrd-P.xOrd=7*ord)
    (hb : (Q.d*Q.xBranch+Q.c)-(P.d*P.xBranch+P.c)=7*branch) :
    endpointCoordinates P Q=abelCoordinates (seriesAt (seedCenter P)) (ord,branch) := by
  have e : pointAt (seriesAt (seedCenter P)) (ord,branch)=elevenCenter Q :=
    pointAt_eq_of_changes _ _ ho hb
  rw [endpointCoordinates,←e,mumford_abel_at_parameters]

theorem endpoint_residue (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7) :
    reduceDirection (endpointCoordinates P Q)=(1,6) := by
  obtain ⟨o,b,ho,hb,ro,rb⟩ := local_changes P Q
  rw [endpoint_coordinates_of_changes P Q o b ho hb,seed_abel_residue,
    first_order_eq P ro rb,direction_ten]

/-- At eleven the two coordinates are the actual sums of the two convergent
primitives, divided by seven. -/
theorem endpoint_primitive (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7) :
    let S := seriesAt (seedCenter P)
    let o : Q₇ := ((Q.xOrd-P.xOrd : Z₇):Q₇)
    let b : Q₇ := (((Q.d*Q.xBranch+Q.c)-(P.d*P.xBranch+P.c) : Z₇):Q₇)
    let I (j : ℕ) := primitive (coefficients (ordForm S j)) o+
      primitive (coefficients (branchForm S j)) b
    (7*((endpointCoordinates P Q).1:Q₇),7*((endpointCoordinates P Q).2:Q₇))=(I 0,I 1) := by
  obtain ⟨o,b,ho,hb,_,_⟩ := local_changes P Q
  dsimp only
  rw [endpoint_coordinates_of_changes P Q o b ho hb,ho,hb]
  apply Prod.ext <;> simp only [abelCoordinates,PadicInt.coe_add,PadicInt.coe_mul,
    show ((7:Z₇):Q₇)=(7:Q₇) from rfl,primitiveDivSeven_coe] <;> field_simp

section Jacobian
variable {J J₇ : Type*} [AddCommGroup J] [AddCommGroup J₇]
variable (classOf : Chart → J) (red : J →+ J₇)
variable (same : red (classOf eleven)=red (classOf seed)) (log : red.ker →+ (Z₇×Z₇))

/-- Agreement at the single seed-to-eleven displacement supplies the local
law in the exact form used by the logarithm certificate. -/
theorem endpoint_localLaw
    (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    (agreement : log (delta classOf red same)=endpointCoordinates P Q)
    (P' : LocalPair seed 32 16 23 14) (Q' : LocalPair eleven 39 44 23 7)
    (ord branch : Z₇) (ho : Q'.xOrd-P'.xOrd=7*ord)
    (hb : (Q'.d*Q'.xBranch+Q'.c)-(P'.d*P'.xBranch+P'.c)=7*branch) :
    reduceDirection (log (delta classOf red same))=firstOrder P' ord branch := by
  rw [agreement,endpoint_residue]
  rw [←seed_abel_residue,←endpoint_coordinates_of_changes P' Q' ord branch ho hb,endpoint_residue]

theorem normalized_log_forty_of_endpoint (H : CantorInterpretation classOf)
    (P : LocalPair seed 32 16 23 14) (Q : LocalPair eleven 39 44 23 7)
    (agreement : log (delta classOf red same)=endpointCoordinates P Q) :
    ∃ D : red.ker, (D : J)=40 • classOf seed ∧ reduceDirection (log D)=(4,3) :=
  normalized_log_forty classOf red H same log (endpoint_localLaw classOf red same log P Q agreement)

end Jacobian

#print axioms endpoint_residue
#print axioms endpoint_primitive
#print axioms endpoint_localLaw
#print axioms normalized_log_forty_of_endpoint
end
end MagicSquareCenter.MixedAbelKernel
