import MagicSquareResearch.MixedCantorGeometryIdeals

/-! Cantor addition in the ideal class group of the affine mixed curve. -/
namespace MagicSquareCenter.MixedCantorGeometry
open Polynomial MixedCantorLog
open scoped nonZeroDivisors
noncomputable section

abbrev AffinePicard := Additive (ClassGroup Affine)
private abbrev K := FractionRing Affine
private abbrev FI := FractionalIdeal Affine⁰ K

private def fractional (I : Ideal Affine) : FI := I

private theorem fractional_mul (I J : Ideal Affine) :
    fractional (I*J) = fractional I*fractional J :=
  FractionalIdeal.coeIdeal_mul I J

private theorem principal_isUnit {z : Affine} (hz : z≠0) : IsUnit (fractional (principal z)) := by
  let zK : Kˣ := Units.mk0 (algebraMap Affine K z)
    (fun h => hz (IsFractionRing.injective Affine K (h.trans (map_zero _).symm)))
  refine ⟨toPrincipalIdeal Affine K zK, ?_⟩
  rw [coe_toPrincipalIdeal]
  exact (FractionalIdeal.coeIdeal_span_singleton z).symm

private theorem mumford_isUnit (A : Chart) (valid : Valid A) : IsUnit (fractional (mumford A)) := by
  apply isUnit_of_mul_isUnit_left (y := fractional (mumford (conjugate A)))
  rw [←fractional_mul,mumford_mul_conjugate valid.2.2.2.2]
  exact principal_isUnit (base_ne_zero valid.1.ne_zero)

private def mumfordUnit (A : Chart) (valid : Valid A) : FIˣ :=
  (mumford_isUnit A valid).unit

private theorem coe_mumfordUnit (A : Chart) (valid : Valid A) :
    (mumfordUnit A valid : FI) = fractional (mumford A) :=
  (mumford_isUnit A valid).unit_spec

private def classMap : FIˣ →* ClassGroup Affine := ClassGroup.mk K

private theorem classMap_principal {I : FIˣ} {z : Affine} (hz : z≠0)
    (h : (I:FI) = fractional (principal z)) : classMap I=1 :=
  (ClassGroup.mk_eq_one_of_coe_ideal h).mpr ⟨z,hz,rfl⟩

/-- On valid charts this is the class of the invertible ideal (u, Y-v).
The chart map is total so that it can instantiate CantorInterpretation. -/
def classOf (A : Chart) : AffinePicard := by
  classical
  exact if h : Valid A then Additive.ofMul (classMap (mumfordUnit A h)) else 0

private theorem classOf_eq {A : Chart} (valid : Valid A) :
    classOf A = Additive.ofMul (classMap (mumfordUnit A valid)) := by
  classical
  simp only [classOf,dif_pos valid]

theorem classOf_add_conjugate {A : Chart} (valid : Valid A) :
    classOf A + classOf (conjugate A) = 0 := by
  rw [classOf_eq valid,classOf_eq (conjugate_valid valid)]
  change classMap (mumfordUnit A valid) * classMap (mumfordUnit (conjugate A) _) = 1
  rw [←map_mul]
  apply classMap_principal (base_ne_zero valid.1.ne_zero)
  rw [Units.val_mul,coe_mumfordUnit,coe_mumfordUnit,←fractional_mul,
    mumford_mul_conjugate valid.2.2.2.2]

private theorem classOf_reduction {A B out : Chart} {W : ℚ[X]} {c : ℚ}
    (validA : Valid A) (validB : Valid B) (validOut : Valid out)
    (hA : A.u∣W-A.v) (hB : B.u∣W-B.v) (h : Reduction A B out W c) :
    classOf out=classOf A+classOf B := by
  have H : classOf A + classOf B + classOf (conjugate out) = 0 := by
    rw [classOf_eq validA,classOf_eq validB,classOf_eq (conjugate_valid validOut)]
    change classMap (mumfordUnit A validA)*classMap (mumfordUnit B validB)*
      classMap (mumfordUnit (conjugate out) _) = 1
    rw [←map_mul,←map_mul]
    apply classMap_principal (Y_sub_ne_zero W)
    rw [Units.val_mul,Units.val_mul,coe_mumfordUnit,coe_mumfordUnit,coe_mumfordUnit,
      ←fractional_mul,←fractional_mul,reduction_ideal hA hB h]
  exact add_right_cancel ((classOf_add_conjugate validOut).trans H.symm)

theorem classOf_secant {A B out : Chart} {W s t : ℚ[X]} {c : ℚ}
    (h : Secant A B out W c s t) : classOf out=classOf A+classOf B := by
  obtain ⟨validA,validB,validOut,_,hA,hB,hR⟩ := h
  exact classOf_reduction validA validB validOut hA hB hR

theorem classOf_tangent {A out : Chart} {W s t : ℚ[X]} {c : ℚ}
    (h : Tangent A out W c s t) : classOf out=classOf A+classOf A := by
  obtain ⟨validA,validOut,_,hA,hR⟩ := h
  exact classOf_reduction validA validA validOut hA hA hR

theorem classOf_branch_two : classOf branch+classOf branch=0 := by
  have h : conjugate branch=branch := by simp [conjugate,branch]
  simpa only [h] using classOf_add_conjugate branch_valid

/-- The arithmetic Cantor certificates give addition in the concrete class
group of the affine coordinate ring. -/
theorem affine_cantor : CantorInterpretation classOf :=
  ⟨classOf_branch_two, classOf_secant, classOf_tangent⟩

theorem eleven_class : classOf eleven=11 • classOf seed :=
  MixedCantorLog.eleven_class affine_cantor

#print axioms classOf_branch_two
#print axioms classOf_secant
#print axioms classOf_tangent
#print axioms affine_cantor
#print axioms eleven_class

end
end MagicSquareCenter.MixedCantorGeometry

